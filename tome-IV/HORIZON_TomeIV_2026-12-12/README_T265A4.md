# T265-A4 — candidat cumulatif

Base : Horizon_T265A3_compile.zip, audit 525 déclarations hors corollaires.
Lean 4.36.0, Mathlib épinglé, aucune modification de l'amont.
Deux modules nouveaux, 8 théorèmes candidats, une structure et une définition.
Les preuves ne sont pas compilées dans l'environnement auteur.

```sh
lake build
lake env lean T265A4Check.lean
python3 -I test_T265A4.py
```
Contrôler les axiomes des huit théorèmes et rejouer leanchecker pour
HorizonCommonScales et HorizonJointBounds. Le script ne contrôle que les
inégalités finies avec des substituts entiers du logarithme. Il ne prouve pas
les résultats analytiques ou les énoncés éventuels.

Entrée suivante : `Horizon.JointBounds.eventually_historical_bounds`,
avec `Horizon.StructureRarity.structural_direction`, `energy_to_BSG_input` et
`direction_local_obstruction`. Les hypothèses BSGPolynomial et SandersDirection
restent explicites ; elles ne sont pas nécessaires aux théorèmes de ce lot.
