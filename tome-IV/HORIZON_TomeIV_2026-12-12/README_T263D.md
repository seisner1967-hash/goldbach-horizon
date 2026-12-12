# HORIZON — T263-D candidat

Base intacte : Horizon_T263C_compile.zip. Seul lakefile.toml a été étendu parmi les fichiers historiques. Versions Lean et Mathlib inchangées. Aucun nouvel import externe.

Depuis le dossier extrait :

```
lake exe cache get
lake build
lake env lean T263DCheck.lean
python test_T263D.py
```

Compiler d'abord HorizonQuarterSieve.lean, puis HorizonQuarterPrefix.lean si un diagnostic ciblé est nécessaire. Aucun compilateur Lean n'est disponible dans l'environnement qui a produit ce dossier ; les 15 théorèmes ne sont pas certifiés. Les tests exacts (modulaires, entiers et rationnels) sont distingués des 160 tests flottants à coefficients complexes arbitraires. Voir NOTE_T263D.md et TEST_T263D.txt.
