# HORIZON T265-A1 — candidat

Base: Horizon_T265B1_compile.zip. Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (inchangés).

Nouveau module : HorizonLocalConversion.lean (10 théorèmes candidats), contrôle : T265A1Check.lean.

```sh
lake build
lake env lean T265A1Check.lean
python3 -I test_T265A1.py
```

Rejouer leanchecker sur HorizonLocalConversion selon la procédure habituelle. Les déclarations ne sont pas comptabilisées comme certifiées avant audit. Voir NOTE_T265A1.md et TEST_T265A1.txt.
