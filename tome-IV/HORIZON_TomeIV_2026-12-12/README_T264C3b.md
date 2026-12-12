# HORIZON T264-C3b — candidat cumulatif
Base : Horizon_T264C3a_compile.zip (393 déclarations d'après l'audit).
Ajouts : HorizonSingularLimit (9 théorèmes), HorizonCompleteMain (4),
T264C3bCheck et documentation/tests. Seul lakefile.toml est étendu.
Aucune compilation Lean nouvelle effectuée.

```
lake build
lake env lean T264C3bCheck.lean
python3 -I test_T264C3b.py
```
Rejouer leanchecker sur HorizonSingularLimit et HorizonCompleteMain,
contrôler les 13 sorties #print axioms et comparer TEST_T264C3b.txt.
Le total de 406 déclarations est seulement prospectif.
La source épinglée amont reste intacte.
