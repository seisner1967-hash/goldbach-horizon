# HORIZON T265-A2 candidat

Base : T265-A1 compilé. Nouveaux fichiers : HorizonGlobalConversion.lean, T265A2Check.lean, NOTE_T265A2.md, README_T265A2.md, test_T265A2.py, TEST_T265A2.txt. Seule extension de lakefile.toml dans la base. Ne pas considérer les douze déclarations comme certifiées avant contre-audit.

```
lake build
lake env lean T265A2Check.lean
python3 -I test_T265A2.py
```

Rejouer leanchecker sur HorizonGlobalConversion selon la procédure locale. Vérifier les axiomes standards et l'identité des sources historiques. Les tests sont scalaires, pas une preuve Lean. Aucune modification de l'amont.
