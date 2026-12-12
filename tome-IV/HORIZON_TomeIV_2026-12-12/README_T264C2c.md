# T264-C2c — candidat
- HorizonMixedDecay.lean : 7 théorèmes, enveloppe mixte et transfert sous PrimitiveGRH avec deux budgets explicites.
- HorizonTransitionBudget.lean : 7 théorèmes, localisation et intégration générique sur bandes, échelle inverse.
- T264C2cCheck.lean : contrôle des axiomes.
- NOTE_T264C2c.md : démonstration papier, bilan et obligations ouvertes.
- test_T264C2c.py et TEST_T264C2c.txt : tests rationnels exacts.

Commandes depuis la racine :
```
lake build
lake env lean T264C2cCheck.lean
python3 -I test_T264C2c.py
```
Rejouer leanchecker pour les deux nouveaux modules selon la procédure locale. Aucun compilateur Lean/Lake disponible dans l'environnement de livraison. Aucun nouveau théorème n'est revendiqué certifié avant audit. Le budget uniforme ponctuel des dérivées n'est pas encore formalisé.
