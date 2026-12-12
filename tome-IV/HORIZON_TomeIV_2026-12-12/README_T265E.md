# Horizon T265-E — candidat

Base : Horizon_T265B2_compile.zip (567 déclarations certifiées selon les journaux).
Ajouts : HorizonGoldbachExceptions.lean, T265ECheck.lean, NOTE_T265E.md, DOSSIER_EXPERT_T265E.md, INTERFACES_T265E.txt, README_T265E.md, test_T265E.py, TEST_T265E.txt.
Seule modification historique : extension des roots de lakefile.toml.

Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

```
lake build
lake env lean T265ECheck.lean
python3 -I test_T265E.py
```

Rejouer le noyau sur HorizonGoldbachExceptions selon la procédure d'audit habituelle. Les huit théorèmes candidats n'ont pas été compilés ici (Lean et Lake indisponibles). Le check inclut aussi un contrôle de la PNT importée, hors compteur des nouveaux théorèmes.
