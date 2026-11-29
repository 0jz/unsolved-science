# Unsolved — From Zero to Known (`unsolved.science`)

Plateforme ouverte multi-domaines de problèmes scientifiques non résolus adossée à **SciNet v1.11.0** (`lukasalthoff/scinet`, CC BY 4.0), avec :
- **6 domaines, 34 champs, 318 sous-champs, 7 262 tâches** et **4 481 topics OpenAlex** importés ;
- **319 problèmes ouverts** sourcés (problèmes phares curatés + Wikipedia + OpenAlex) ;
- **Vérificateurs exécutables** (`verifiers/`) + CI GitHub Actions gratuite (`.github/workflows/verify-pr.yml`) ;
- **Site 100 % statique** (`web/`) à coût serveur quasi nul (BYOC : *Bring Your Own Compute*).

## Commandes rapides

```bash
# 1. Ré-importer la taxonomie SciNet v1.11.0
python scripts/import_scinet.py

# 2. Ré-ingérer les problèmes ouverts (Wikipedia + OpenAlex)
python scripts/ingest_open_problems.py

# 3. Valider tout le catalogue
python scripts/validate_problems.py

# 4. Tester les vérificateurs exécutables
python verifiers/cs-0001-matmul-rank/verify.py verifiers/cs-0001-matmul-rank/example_strassen_2x2.json
python verifiers/phys-0001-qldpc/verify.py verifiers/phys-0001-qldpc/example_steane_7_1_3.json
python verifiers/hlth-0001-nowcasting/verify.py verifiers/hlth-0001-nowcasting/example_baseline_submission.json

# 5. Prévisualiser localement
python -m http.server 8080 --directory web
```
