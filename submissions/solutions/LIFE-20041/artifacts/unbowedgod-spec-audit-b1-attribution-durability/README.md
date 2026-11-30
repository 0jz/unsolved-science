# LIFE-20041-B1 weed-loss attribution and durability

B1 uses world cereal yield and the food production index as descriptive benchmarks. Both can meet their elevated thresholds for two consecutive years under the fertilizer guardrail while weed loss worsens in every cereal stratum. In the seedbank model, three programs have the same first-season survivors and crop loss but different seed renewal and later losses. These synthetic witnesses motivate a field test that measures the weed-attributable deficit and subsequent renewal over a registered horizon.

## Exact attribution witnesses

### Yield ceiling at fixed potential

For a fixed eligible area, fixed crop and place weights, and fixed weed-free yield $P>0$, observed yield is $Y_t=P(1-L_t)$. Here $L_t$ is the residual weed loss as a fraction of weed-free yield. For $0\le L_1\le L_0<1$,

```text
(Y₁ − Y₀) / Y₀ = (L₀ − L₁) / (1 − L₀) ≤ L₀ / (1 − L₀).
```

At the editorial's illustrative $L_0=1/10$, full removal adds $1/9$ of observed yield and halving adds $1/18$. From B1's printed 4,121.71 kg/ha, those yields are exactly 412171/90 and 7831249/1800 kg/ha, about 4,579.677778 and 4,350.693889. The printed B1 target, 5,152.14 kg/ha, is 1,030.43 kg/ha above baseline and 128804/225 kg/ha (about 572.462222) above the full-removal ceiling. At fixed potential the minimum initial loss for full removal to reach the exact target is 103043/515214, about 20.000039%. A nominal 25% observed-yield gain needs baseline loss of at least 1/5 for full removal or 1/3 for half removal.

If potential is allowed to change with baseline loss fixed at 10%, reaching a nominal 25% gain requires at least 12.5% more potential under full removal or 18.421053% more under half removal. With 10% defined against *observed* yield instead, the full and half gains at fixed potential are 10% and 5%. The editorial supplies an illustrative premise. Its applicability to the 2019 WLD baseline remains unmeasured. [2020 editorial](https://doi.org/10.3389/fagro.2019.00003)

### Two-year reversal with both co-primaries

Use two synthetic cereals with fixed weed-free yields of 6,000 and 2,500 kg/ha. Keep total cereal harvested area and arable area constant. Let $w_t$ be the high-yield cereal's harvested-area share and use $w_t=[Y_t/(1-L_t)-2500]/3500$ to hit the printed aggregate $Y_t$. The same construction works for nearby unrounded thresholds while the resulting share remains between zero and one.

| Synthetic year | High cereal area share | High / low yield (kg/ha) | Loss in each cereal | Cereal yield (kg/ha) | Food index | Fertilizer (kg/arable ha) |
|---|---:|---:|---:|---:|---:|---:|
| Baseline | 187171/315000 | 5,400 / 2,250 | 10% | 4,121.71 | 106.12 | 135.00 |
| 1 | 146357/155750 | 5,340 / 2,225 | 11% | 5,152.14 | 132.65 | 135.00 |
| 2 | 146357/155750 | 5,340 / 2,225 | 11% | 5,152.14 | 132.65 | 135.00 |

Within each cereal, yield falls by 1/90 relative and residual loss rises by one percentage point. Production-weighted aggregate residual loss also rises by one point. The composition term at baseline yields is +9686041/8900 kg/ha (about +1,088.319213), while within-stratum change at the later shares contributes −257607/4450 kg/ha (about −57.889213). Each stratum keeps its potential yield, and shifting its weight changes aggregate potential. With fixed weights, an unobserved potential still leaves weed loss unidentified. Any feasible stratum loss can reproduce its observed yield by setting potential to observed yield divided by one minus the loss.

In a harmonized frame, the absolute composition term is at most half the sum of absolute share changes times the range of baseline stratum yields. This bound follows because the shares transferred in and out have the same total mass. Even if potential is confined to $[P_{\min},P_{\max}]$, observed yield $Y>0$ alone puts loss in $[\max(0,1-Y/P_{\min}),1-Y/P_{\max}]$ when $Y\le P_{\max}$. Establishing a strict direction from these bounds requires strictly ordered intervals for the two periods.

For the food index, use a fixed-price Laspeyres sum of net quantities after seed and feed deductions. Assign both cereals equal fixed prices and a fixed proportional deduction. With constant cereal area and a base normalization yielding a cereal contribution of 40, the later cereal contribution is exactly $40(515214/412171)$. Set the positive net noncereal contribution to $106.12-40$ at baseline and $132.65-40(515214/412171)$ in both later years. This gives the printed food threshold as well as the cereal threshold for two consecutive years. Fertilizer intensity is 135.00 throughout, below 135.46. The shares and commodities are design values in a harmonized synthetic frame. [FAO index methodology](https://files-faostat.fao.org/production/QI/QI_e.pdf) · [WDI cereal-yield definition](https://databank.worldbank.org/metadataglossary/world-development-indicators/series/AG.YLD.CREL.KG) · [WDI fertilizer definition](https://databank.worldbank.org/metadataglossary/world-development-indicators/series/AG.CON.FERT.ZS)

## Matched-arm durability witness

All three arms start with A, 100 crop plants/m², 500 viable seeds/m² and dominance $h=0.50$. Harvest weed seed control (HWSC) captures 60% of new viable seed return after the Year-1 crop competition. Loss is a percentage of weed-free yield. Survivor counts, viable return and bank density are per m².

| Program | Y1 survivors | Y1 loss % | Y1 viable return | End Y1 bank | Y2 loss % | End Y5 bank | End Y10 bank | Y10 loss % |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Single A | 0.4021813082 | 0.0757441633 | 43.2572722 | 93.6572722 | 0.0170762 | 27,717.4035 | 36,558.6275 | 59.3156536 |
| A/B rotation, starts at A | 0.4021813082 | 0.0757441633 | 43.2572722 | 93.6572722 | 1.3864610 | 4,137.1096 | 33,828.8153 | 54.1231025 |
| Single A + HWSC only | 0.4021813082 | 0.0757441633 | 17.3029089 | 67.7029089 | 0.0114170 | 1,452.3149 | 14,363.3919 | 58.2869925 |

The first row of the rotation trajectory equals the first row for single A in every field. For HWSC-only, in-season survivors, loss and adult allele frequencies match that row exactly. Its viable return is 40% of single A, and the difference in the Year-1 banks is the captured seed density. For a fixed Year-2 action with survival $s_{2j}$, Year-2 survivors without capture minus those with capture equal $gvHN_{1,0}\sum_j s_{2j}\pi_{1j}$, where $N_{1,0}$ is the no-capture Year-1 return and $\pi_{1j}$ is the new-seed genotype fraction. The difference is positive if captured seeds would have recruited survivors. Y10 is the B phase of rotation. Evaluate periodic programs at equivalent phases across cycles.

At $h=0.25$, single A first reaches bank $q_A\ge0.95$ in Y6 and $q_A\ge0.99$ in Y7. Its Y7 bank is 36,125.5674 seeds/m² at $q_A=0.994624$, with 40.771775% of weed-free yield retained. For the weak mixture with canopy and harvest control, at $h=0.50$ the bank rises from 0.0394469 in Y9 to 0.0592231 in Y10 and 4,658.9333 seeds/m² in Y15. Its Y10 $q_A=0.427901$ represents just 0.0506832 A copies/m². At $h=0.25$ the same program has a bank of 0.0064085 in Y10 and 13,355.0629 in Y30, despite a rare-heterozygote multiplier below one. These are expected densities in a deterministic model.

## Equations and season clock

For seedbank genotype $j$, $B_{t-1,j}$ is the viable density at the start of season $t$. Emergence $g$, background seedling survival $v$ and action survival $s_{tj}$ precede competition. Dormant mortality $m$ applies to non-germinants. The loss $L_t$ pertains to the current crop. Harvest capture $H$ affects the new viable return $N_t$, which joins the end-season bank without a separate summer mortality step.

```text
d = (1 − g)(1 − m),    X_tj = g v s_tj B_(t−1,j),    W_t = sum_j X_tj
f_j = (1 − c a_j/2)(1 − c b_j/2),    C = 25 + 3D
L_t = L_max (0.33 W_t) / (5 + D + 0.33 W_t)
N_t = (1 − H) K sum_j(f_j X_tj) / (C + W_t)
B_tj = d B_(t−1,j) + N_t π_tj
```

The two loci are initially independent with $q_0$ at each. Of four haplotypes there are ten unordered diplotypes. Each adult's two parental and two recombinant gamete draws have probability 1/4, with repeats for some genotypes. Both double-heterozygote phases transmit all four haplotypes equally. Random union in the shared, fecundity-weighted gamete pool gives new-seed probabilities $G_u^2$ and $2G_uG_v$. Dormant mixtures and selected adults can depart from random-mating proportions. A locus with zero bank or adult denominator has undefined frequency in that compartment. Interior initial frequencies and positive dormant carryover retain some original susceptible mass at every finite mathematical step. Displayed frequencies can round to 1.0.

Dosage-specific survival interpolates the susceptible and resistant margins using dominance $h$ at dosage one, then adds a share $e$ of the remaining kill probability to survival. The mixture interpolates independent joint survival $s_As_B$ and the feasible upper bound $\min(s_A,s_B)$ with weight $\rho\in[0,1]$. The implied Bernoulli correlation for interior margins is $\rho[\min(s_A,s_B)-s_As_B]/\sqrt{s_A(1-s_A)s_B(1-s_B)}$. Matched-A joint survival is at most the same A margin for every genotype. The weak mixture uses 0.10 and 0.10 susceptible margins, giving 0.01 at $\rho=0$ versus 0.001 for single A. Its weaker early showing follows from those inputs. Comparisons hold weed-free yield fixed. Increasing canopy density also changes crop competition, so the canopy arms are distinct from the matched harvest-only arm.

Since $N_t\le(1-H)K$, the closed bank with fixed $d<1$ is bounded above by $d^tB_0+(1-H)K(1-d^t)/(1-d)$. With one homozygous haplotype under a constant action, write $\theta=gvs$. The scalar bank recurrence is $B'=dB+(1-H)Kf\theta B/(C+\theta B)$. For $\theta>0$ the positive equilibrium is $B_*=(1-H)Kf/(1-d)-C/\theta$ when the low-density multiplier $\lambda=d+(1-H)Kf\theta/C$ exceeds one. At equality, positive banks still decrease without a uniform geometric factor below one. If $\theta=0$, only carryover remains. A maximum genotype multiplier below one gives uniform contraction for this closed bank. Rotation requires bounds over the complete cycle.

Mendelian transmission gives the exact update $R'_A=dR_A+(1-H)K\sum_j a_jf_jX_j/(C+W)$ for absolute A copies, with the corresponding B dosage used for B copies. The rare-copy multiplier $\lambda_H$ describes absolute A copies when rare copies are predominantly in single heterozygotes near a low-density reproducing susceptible population, with negligible second-locus co-resistance. The local frequency multiplier is $\lambda_H/\lambda_S$. The doubly resistant multiplier uses the homozygous AB/AB genotype.

| Program | $\lambda_S$ | $\lambda_H$ | $\lambda_{AB/AB}$ |
|---|---:|---:|---:|
| Single A, $h=0.50$ | 0.1873415385 | 40.2225390000 | 74.2993515385 |
| Weak mixture + canopy + HWSC, $h=0.50$ | 0.3235801980 | 1.2411561386 | 18.2463863663 |
| Weak mixture + canopy + HWSC, $h=0.25$ | 0.3235801980 | 0.7795834158 | 18.2463863663 |

For the weak mixture with canopy, strict contraction in the sense of a uniform geometric factor below one requires
$H>H^*=1-(1-d)C/[Kgv\max_j(f_js_j)]$.
The cutoff is exactly 24929619/25383715 (about 98.211074%) without costs, or 1796376543/1832704223 (about 98.017810%) at the reference cost. The maximum $f_js_j=0.81450625$ with costs occurs in AB/AB. At $H=0.60$ the one-genotype AB/AB equilibrium is about 13,355.0664 seeds/m². These are model-specific calculations.

### Reference parameters and scope

| Inputs | Reference values and origin |
|---|---|
| Seedbank and competition | The initial bank is 500 viable seeds/m². $K=35{,}000$ seeds/m² per season, $D$ is 100 or 160 crop plants/m², and $L_{max}=0.60$. The RIM competition and fecundity terms supply the functional shapes and coefficients 0.33, 5, 25 and 3. The canopy comparison keeps the same loss asymptote and weed-free yield. [Density-loss function](https://doi.org/10.1111/j.1744-7348.1985.tb01567.x) · [RIM equations 1–2](https://doi.org/10.1016/S0308-521X(03)00089-1) |
| Emergence and harvest | Use $g=0.82$, $v=0.98$ and $m=0.44$ throughout. $H$ is 0.60 for harvest arms and zero otherwise. The multispecies RIM includes late emergence. This model puts all emergence before control and collapses 20% and 30% sequential dormant mortality to 44%. The harvest value is a literature modeling input within a reported 40–80% capture range. [Multispecies RIM Table 1](https://doi.org/10.1614/P2002-118) · [Harvest simulation tables](https://doi.org/10.1046/j.0043-1737.2003.00356.x) |
| Genetics and delivery | $q_0=10^{-6}$ per locus, $h=0.50, c=0.05, e=\rho=0$. Susceptible A is 0.001 alone and 0.10 in the weak mixture. Susceptible B has its own 0.10 setting. Resistant survival is 0.95. These are abstract design values. The 0.0043 sweep level comes from a different selection experiment. [Selection experiment](https://doi.org/10.1038/sj.hdy.6800751) |

The closed deterministic model omits finite-population recruitment and mating limits, migration, crop injury, within-scenario variation in emergence timing and delivery, and additional resistance mechanisms. The initial density corresponds to ten expected resistant copies per locus per hectare. Sparse modeled values, including the rebound examples, need independent biological evidence for field interpretation. The joint parameter set has no population-specific calibration, and sweep counts have no probability interpretation.

## Proposed intervention gate

Preregister eligible management units, fixed weights, crop phases, weed guild, assignment, missing-data and rescue rules, and candidate versus local practice. Use blocked independent units and paired randomized ordinary and weed-exclusion subplots in both arms. Hold within-pair agronomy fixed, measure injury and disturbance, and account for clusters and spillover. Measure ordinary yield $Y_z$ and positive exclusion yield $P_z$ per assigned hectare at a fixed moisture content, including failures. Report both yields, the absolute deficit and $L_z=1-Y_z/P_z$.

For halving, require a lower bound on $L_C$ above a registered positive minimum, an upper bound on $L_I-0.5L_C$ at or below zero, and a lower bound on $Y_I-(1-\delta_Y)Y_C$ at or above zero for a prespecified acceptable output margin $\delta_Y$. An output-gain claim requires a strictly positive lower bound on $Y_I-Y_C$. If exclusion yields differ between arms, the loss fraction can halve at equal ordinary yield. A nonsignificant harm test alone does not establish that harm is within the prespecified margin.

Justify the horizon using viable-seed persistence and full management cycles. Register sampling depth, viability and assay rules, bank reductions from candidate baseline and versus the comparator, rebound limits, and bounds on absolute resistant viable-seed density. Report viable seed return and bank density separately, with frequencies, detection limits and joint resistance where relevant. Sample annually and compare like phases across at least two cycles for periodic programs. Use simultaneous one-sided bounds, prospective joint power and independent replication. A missing or imprecise mandatory endpoint leaves the claim inconclusive if it can change the decision. Scope any conclusion to the measured population and interval.

## Dated provenance ledger

The companion submission JSON identifies the recorded source URLs, retrieval times and SHA-256 hashes for the FAOSTAT archives and World Bank responses. Dates below describe the evidence accessed on 2026-11-30 UTC. Rolling sources can revise historical observations.

| Source | Recorded evidence and interpretation |
|---|---|
| FAOSTAT World, area 5000 | RP (2026-07-30) and RL (2026-10-02), flag E, give herbicide active ingredient 1,820,667 → 2,033,987 t and cropland 1,571,259.23 → 1,587,711.48 thousand ha from 2019 to 2024. Dividing gives 1.158731141 → 1.281080993 kg/cropland ha. QCL (2025-12-31), flag A, gives primary cereal yield 4,124.6 → 4,205.8 kg/harvested ha and production 2.9661 → 3.1332 billion t. Crop production shares and harvested-area shares use different denominators. [Bulk catalog](https://bulks-faostat.fao.org/production/datasets_E.json) · [FAO data-use terms](https://www.fao.org/contact-us/terms/db-terms-of-use/) |
| World Bank WLD, updated 2026-11-11 | For 2019, 2023 and 2024, respectively, cereal yield is 4,121.71 and 4,229.28 kg/harvested ha, then missing. The food index is 106.12, 114.27 and 115.90. Fertilizer is 135.46 and 136.46 kg/arable ha, then missing. Values are rounded. The 2023 observations fail the thresholds. 2024 already fails the 132.65 food-index threshold, while cereal yield and fertilizer intensity are unavailable for that year. [Yield API](https://api.worldbank.org/v2/country/WLD/indicator/AG.YLD.CREL.KG?format=json&date=2015:2025) · [Food API](https://api.worldbank.org/v2/country/WLD/indicator/AG.PRD.FOOD.XD?format=json&date=2015:2025) · [Fertilizer API](https://api.worldbank.org/v2/country/WLD/indicator/AG.CON.FERT.ZS?format=json&date=2015:2025) · [WDI license](https://datacatalog.worldbank.org/search/dataset/0037712/world-development-indicators) |
| International Herbicide-Resistant Weed Database | The status dated 2026-11-29 reports 550 species-by-site-of-action cases globally. Its U.S. table reports 138 and the U.S. historical chart payload reaches 177 in 2025. The interface definitions and windows underlying the discrepancy remain unresolved. These counts lack a prevalence denominator. [Status](https://www.weedscience.org/Home.aspx) · [Country table](https://www.weedscience.org/Pages/CountrySummary.aspx) · [U.S. graph](https://www.weedscience.org/Graphs/chronologicalIncreaseuSA.aspx) |
| Published loss estimates | Table 1 of the 2006 synthesis covers 19 regions in 2001–03 and gives global maize potential and actual weed losses of 40.3% and 10.5% of attainable yield. The 2018 India journal study covers 1,581 trials in 18 states, 2003–14. The ICAR bulletin covers 1,821 trials across 16 crops, 2003–04 to 2014–15, and defines actual loss versus farmer practice and potential loss versus the weedy check, each relative to a weed-free reference. [2006 synthesis](https://doi.org/10.1017/S0021859605005708) · [2018 journal study](https://doi.org/10.1016/j.cropro.2018.01.007) · [ICAR bulletin](https://dwr.org.in/Downloads/Technical_Bulletin/Yield%20loss%20estimation%2017.pdf) |
| HRAC Groups 33 and 28 | Group 33 cyclopyrimorate target publication was in 2018, Japanese registration in September 2019, and the development paper reports first product launch in 2021. Group 28 tetflupyrolimet target publication was in 2023 and FMC announced Peru approval in April 2025. First commercial sale for Group 28 remains unverified in this ledger. Target publication, classification, registration and first sale are distinct milestones. [HRAC classification](https://hracglobal.com/tools/2026-hrac-global-herbicide-moa-classification) · [Group 33 mechanism](https://doi.org/10.1584/jpestics.D18-008) · [Japan registration](https://jp.mitsuichemicals.com/jp/release/2019/2019_0924/index.htm) · [Launch account](https://www.jstage.jst.go.jp/article/weed/71/2/71_41/_article/-char/en) · [Group 28 discovery paper](https://doi.org/10.1021/acs.jafc.3c01634) · [Approval announcement](https://www.fmc.com/en/articles/fmc-corporation-secures-first-global-registration-agricultural-breakthrough-dodhylextm) |

## Offline replay

Run these commands from the artifact folder with Python 3.10 or newer.

```sh
python3.12 -B proto_sim.py --check
python3.12 -O -B proto_sim.py --check
python3.12 -B proto_sim.py --json
python3.12 -B proto_sim.py
python3.12 -B proto_sim.py --dominance 0.25
python3.12 -B proto_sim.py --sweep
python3.12 -B proto_sim.py --sweep-csv
python3.12 -B proto_sim.py --delivery-stress
```

The JSON includes exact fractions with decimal approximations, fixed reference witnesses, and per-season trajectories for all eight arms. `--years` and `--dominance` change the trajectory display while the reference witnesses retain their stated settings. Python versions can differ at the last digits of floating-point trajectories. Both CSV outputs label percent loss as `pct`. Empty frequency cells mean the denominator is zero. The 4,860-setting main sweep uses five programs and requires at least seven seasons for the Y7 crossing count. The 108-setting delivery grid varies shared escape, kill erosion, seed capacity and harvest capture for the weak mixture with canopy and harvest control. The runner reads no source archives and makes no network requests.
