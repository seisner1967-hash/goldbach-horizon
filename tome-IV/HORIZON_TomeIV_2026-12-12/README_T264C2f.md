# T264-C2f — candidat cumulatif

Base inchangée sauf extension de `lakefile.toml`. `HorizonSemiAggregation.lean` (12 théorèmes), `HorizonChannelDistribution.lean` (5), `T264C2fCheck.lean` (17 contrôles #print axioms).

À auditer :

```
lake build
lake env lean T264C2fCheck.lean
python3 -I test_T264C2f.py
```

Rejouer leanchecker sur les deux nouveaux modules selon la procédure cumulative habituelle. Lean/Lake absents de l'environnement de livraison ; aucune compilation nouvelle n'a été effectuée. Le test Python vérifie des identités combinatoires et rationnelles, non les preuves Lean ou GRH. Le fichier amont épinglé est conservé tel quel.
