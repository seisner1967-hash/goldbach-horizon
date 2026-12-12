# T265-B1 — candidat

Base cumulative T265-B0 compilée. Deux modules nouveaux : HorizonStructureInput (8 théorèmes), HorizonStructureRarity (8 théorèmes). 16 déclarations candidates, total potentiel 488 après audit. Les définitions BSGPolynomial et SandersDirection sont des Prop explicites, non des axiomes. LocalCap conserve une borne distincte Hmax sur le nombre de termes.

Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, inchangés. Lean et Lake absents de l'environnement de rédaction : aucune compilation ni leanchecker effectués ici. Contrôle à effectuer dans l'environnement épinglé :

```
lake build
lake env lean T265B1Check.lean
python3 -I test_T265B1.py
```

Rejeu du noyau : HorizonStructureInput et HorizonStructureRarity. Les #print axioms ne suffisent pas à décharger les antécédents des énoncés : vérifier les signatures aussi. Tests finis déterministes uniquement, voir TEST_T265B1.txt et NOTE_T265B1.md.
