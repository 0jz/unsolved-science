from collections import Counter
from fractions import Fraction

N = 100


def make_scores(concentrated):
    scores = [[2 if row == col else 0 for col in range(N)] for row in range(N)]
    for col in range(1, N):
        row = 0 if concentrated else col - 1
        scores[row][col] = 2 + col
    return scores


def measure(scores):
    genuine = Counter(scores[row][row] for row in range(N))
    impostor = Counter(scores[row][col] for row in range(N) for col in range(N) if row != col)
    positives = sum(genuine.values())
    negatives = sum(impostor.values())
    thresholds = sorted(genuine.keys() | impostor.keys(), reverse=True)
    tp = fp = 0
    roc = [(thresholds[0] + 1, Fraction(0), Fraction(0))]
    for threshold in thresholds:
        tp += genuine[threshold]
        fp += impostor[threshold]
        roc.append((threshold, Fraction(fp, negatives), Fraction(tp, positives)))
    twice_wins = sum(
        gp * ip * (2 * int(gs > ins) + int(gs == ins))
        for gs, gp in genuine.items() for ins, ip in impostor.items()
    )
    auc = Fraction(twice_wins, 2 * positives * negatives)
    maxima = [max(row) for row in scores]
    assert all(row.count(best) == 1 for row, best in zip(scores, maxima))
    rank_one = Fraction(sum(scores[i][i] == maxima[i] for i in range(N)), N)
    return roc, auc, rank_one


def main():
    spread = make_scores(False)
    concentrated = make_scores(True)
    for col in range(N):
        assert Counter(spread[row][col] for row in range(N) if row != col) == Counter(
            concentrated[row][col] for row in range(N) if row != col
        )
    roc_a, auc_a, rank_a = measure(spread)
    roc_b, auc_b, rank_b = measure(concentrated)
    assert roc_a == roc_b
    assert auc_a == auc_b == Fraction(99, 100)
    assert (rank_a, rank_b) == (Fraction(1, 100), Fraction(99, 100))
    gap = 100 * (rank_b - rank_a)
    print(f'Full threshold-indexed verification ROC: {len(roc_a)} identical points')
    print(f'Exact verification AUC: {auc_a} for both score tables')
    print(f'Exact rank-1 identification: {rank_a} spread, {rank_b} concentrated')
    print(f'Rank-1 gap: {gap} percentage points; all probe winners are unique')


if __name__ == '__main__':
    main()
