#!/usr/bin/env python3
"""Evaluate 4- and 11-day nowcasts on pinned US and German archives."""

import argparse
import hashlib
import json
from pathlib import Path

import numpy as np
import pandas as pd


US_HASH = '6309bfd879dad2667c6bc358db8a4989aa54c5e2e346ae10e512b08efecdddd1'
DE_HASH = '748d7a124216959725ff760b5d195846e14827d901f70ed59c4f0304a36057b0'
QUANTILES = np.array([.05, .25, .5, .75, .95])
AGES = (4, 11)
MATURITY = 46
HISTORY_MAX = 52
HISTORY_MIN = 12
MAX_HISTORY_AGE = pd.Timedelta(weeks=78)
MODELS = ('raw_center', 'chain_ladder_center', 'log_revision')


def check_hash(path, expected):
    with path.open('rb') as source:
        actual = hashlib.file_digest(source, 'sha256').hexdigest()
    if expected and actual != expected:
        raise ValueError(f'Archive hash mismatch for {path}: {actual}')


def load_us(path):
    check_hash(path, US_HASH)
    data = pd.read_csv(path, dtype={'location': str}, usecols=[
        'as_of', 'target', 'target_end_date', 'location', 'observation',
    ], parse_dates=['as_of', 'target_end_date'])
    data = data[data.target.eq('wk inc flu hosp')].copy()
    # Before July 2025, FluSight archived the Saturday reference date, not its
    # Wednesday release date. Use only the explicit release-date era.
    data = data[data.as_of.gt(pd.Timestamp('2025-07-05'))].copy()
    data['age'] = (data.as_of - data.target_end_date).dt.days
    data = data[data.age.isin((*AGES, MATURITY))]
    cohorts = data.pivot(index=['location', 'target_end_date'], columns='age', values='observation')
    cohorts.index = cohorts.index.set_names(['location', 'week_end'])
    return cohorts


def load_germany(path):
    check_hash(path, DE_HASH)
    lag_columns = [f'value_{age}d' for age in range(MATURITY + 7)]
    data = pd.read_csv(path, usecols=['date', 'location', 'age_group', *lag_columns], parse_dates=['date'])
    data = data[data.age_group.eq('00+')].copy()
    # A week ends on Saturday. Each dated daily count is summed only over the
    # increments available at the same Wednesday snapshot for the entire week.
    days_to_week_end = (5 - data.date.dt.dayofweek) % 7
    data['week_end'] = data.date + pd.to_timedelta(days_to_week_end, unit='D')
    cumulative = data[lag_columns].to_numpy(dtype=float).cumsum(axis=1)
    row_index = np.arange(len(data))
    for age in (*AGES, MATURITY):
        data[age] = cumulative[row_index, days_to_week_end.to_numpy() + age]
    grouped = data.groupby(['location', 'week_end'])
    return grouped[[*AGES, MATURITY]].sum(min_count=7).where(grouped.size() == 7, axis=0)


def score(quantiles, truth):
    residuals = truth - quantiles
    wis = .4 * np.maximum(QUANTILES * residuals, (QUANTILES - 1) * residuals).sum()
    cover90 = quantiles[0] <= truth <= quantiles[-1]
    cover50 = quantiles[1] <= truth <= quantiles[-2]
    return wis, cover90, cover50


def fit_at_origin(local, age, week, observation):
    issue = week + pd.Timedelta(days=age)
    released = local.index + pd.Timedelta(days=MATURITY)
    within_window = (released <= issue) & (released >= issue - MAX_HISTORY_AGE)
    prior = local.loc[within_window, [age, MATURITY]].dropna()
    prior = prior[(prior >= 0).all(axis=1)].tail(HISTORY_MAX)
    if len(prior) < HISTORY_MIN:
        return {}, len(prior)

    assert (prior.index < week).all()
    assert (prior.index + pd.Timedelta(days=MATURITY) <= issue).all()
    revisions = np.log1p(prior[MATURITY]) - np.log1p(prior[age])
    revision_quantiles = np.quantile(revisions, QUANTILES)
    median = revision_quantiles[2]
    spread = revision_quantiles - median
    mature_total = prior[MATURITY].sum() + len(prior)
    initial_total = prior[age].sum() + len(prior)
    chain_ladder = np.log(mature_total / initial_total)
    predictions = {}
    for model, shift in zip(MODELS, (0.0, chain_ladder, median), strict=True):
        predictions[model] = np.maximum(0, np.expm1(np.log1p(observation) + shift + spread))
    return predictions, len(prior)


def evaluate(cohorts):
    records = []
    for location, local in cohorts.groupby(level='location'):
        local = local.droplevel('location').sort_index()
        local.index = pd.DatetimeIndex(local.index)
        for age in AGES:
            current_observations = local.loc[local[age] >= 0, age]
            for week, observation in current_observations.items():
                predictions, training_pairs = fit_at_origin(local, age, week, observation)
                truth = local.at[week, MATURITY]
                if pd.isna(truth) or truth < 0:
                    continue
                for model, quantiles in predictions.items():
                    wis, cover90, cover50 = score(quantiles, truth)
                    records.append((week, location, age, model, truth,
                                    wis, cover90, cover50, training_pairs))
    return pd.DataFrame.from_records(records, columns=[
        'week_end', 'location', 'age', 'model', 'truth', 'wis', 'cover90', 'cover50', 'training_pairs',
    ])


def summarize(country, scored):
    national = {'US': 'US', 'DE': 'DE'}[country]
    summary = []
    for level, chunk in [('national', scored[scored.location.eq(national)]),
                         ('subnational', scored[scored.location.ne(national)])]:
        for (age, model), model_scores in chunk.groupby(['age', 'model']):
            summary.append({
                'country': country,
                'level': level,
                'age_in_days': int(age),
                'model': model,
                'forecasts': len(model_scores),
                'separate_weeks': model_scores.week_end.nunique(),
                'locations': model_scores.location.nunique(),
                'first_scored_week': str(model_scores.week_end.min().date()),
                'last_scored_week': str(model_scores.week_end.max().date()),
                'minimum_training_pairs': int(model_scores.training_pairs.min()),
                'mean_wis': float(model_scores.wis.mean()),
                'wis_divided_by_mean_target': float(model_scores.wis.mean() / model_scores.truth.mean()),
                'coverage_90': float(model_scores.cover90.mean()),
                'coverage_50': float(model_scores.cover50.mean()),
            })
    return summary


def check_origin_invariance():
    dates = pd.date_range('2022-01-01', periods=35, freq='W-SAT')
    observations = np.arange(100, 135)
    local = pd.DataFrame({4: observations, 11: observations + 5, MATURITY: observations + 10}, index=dates)
    for age in AGES:
        week = dates[25]
        issue = week + pd.Timedelta(days=age)
        original, count = fit_at_origin(local, age, week, local.at[week, age])
        perturbed = local.copy()
        unpublished = perturbed.index + pd.Timedelta(days=MATURITY) > issue
        perturbed.loc[unpublished, MATURITY] = -1
        perturbed.loc[perturbed.index > week, age] *= 20
        changed, new_count = fit_at_origin(perturbed, age, week, local.at[week, age])
        assert count == new_count and count >= HISTORY_MIN
        for model in MODELS:
            np.testing.assert_array_equal(original[model], changed[model])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('flusight', type=Path)
    parser.add_argument('germany', type=Path)
    args = parser.parse_args()
    check_origin_invariance()
    outputs = []
    for country, loader, path in [('US', load_us, args.flusight), ('DE', load_germany, args.germany)]:
        outputs.extend(summarize(country, evaluate(loader(path))))
    print(json.dumps(outputs, indent=2))


if __name__ == '__main__':
    main()
