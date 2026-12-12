# T263-D bis — candidat

Projet cumulatif, Lean 4.36.0 / Mathlib fc4f59e5. Les fichiers historiques de l'archive compilée T263-D sont inchangés sauf l'extension de lakefile.toml. Les 13 nouveaux théorèmes de HorizonQuarterArithmetic.lean sont des candidats sans nouvelle déclaration axiomatique, sans validation noyau dans l'environnement d'auteur.

```sh
lake exe cache get
lake build
lake env lean T263D1Check.lean
python test_T263D1.py
```

Les tests Python requièrent SymPy. Voir NOTE_T263D1.md pour la preuve papier, les choix de formalisation et les limites.
