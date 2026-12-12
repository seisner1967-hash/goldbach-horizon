# HORIZON T264-D1 — candidat cumulatif

Base : Horizon_T264C3b_compile.zip. Tous les fichiers historiques sont conservés à l'octet sauf lakefile.toml (trois racines supplémentaires). Ne pas modifier les sources amont.

Nouveaux modules : HorizonFiniteEnergy (6 théorèmes), HorizonEnergyAssembly (8 théorèmes). Voir NOTE_T264D1.md pour la preuve papier, les conditions et les obligations restantes.

Vérifications à effectuer dans l'environnement Lean 4.36.0 / Mathlib épinglé :

```sh
lake build
lake env lean T264D1Check.lean
python3 -I test_T264D1.py
```

Rejouer leanchecker sur les deux nouveaux modules. Aucune compilation Lean n'a été effectuée par l'auteur de ce candidat. Le compteur potentiel après validation est 420 déclarations, hors corollaire d'audit.
