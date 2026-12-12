# HORIZON T264-A (candidat)

Base : Horizon_T263F3_compile.zip (journal historique, 176 théorèmes et le corollaire d'audit). Tous les fichiers historiques sont inchangés sauf extension des racines de lakefile.toml.

Nouveaux modules : HorizonGlobalNorm.lean, HorizonChannelMass.lean. 17 théorèmes candidats. T264ACheck.lean liste leurs dépendances axiomatiques.

Dans l'environnement Lean 4.36.0 / Mathlib fc4f59e5 :

```
lake build
lake env lean T264ACheck.lean
python test_T264A.py
```

Rejouer leanchecker sur les deux nouveaux modules en plus des 27 modules historiques. Le compilateur n'était pas disponible chez l'auteur de T264-A. Les 4949 tests sont 2150 contrôles entiers exacts et 2799 contrôles numériques en flottants, pas une preuve par intervalles. Voir TEST_T264A.txt et NOTE_T264A.md.

La source amont n'est toujours pas une racine de compilation.
