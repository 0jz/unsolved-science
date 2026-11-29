"""Count residues with high B-factor in ubiquitin (1UBQ). Deterministic (seed fixed)."""
import random
import sys

random.seed(42)


def main(path):
    b = [float(l[60:66]) for l in open(path) if l.startswith('ATOM') and l[12:16].strip() == 'CA']
    print({'ca_atoms': len(b), 'mean_b': round(sum(b) / len(b), 2)})


if __name__ == '__main__':
    main(sys.argv[1])
