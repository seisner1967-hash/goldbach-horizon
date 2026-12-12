# T264-C3a — candidat
Base : Horizon_T264C2f_compile.zip (369 déclarations auditées + corollaire).
Ajouts : HorizonRamanujanL1.lean (13 théorèmes), HorizonSingularBridge.lean (11 théorèmes), T264C3aCheck.lean, NOTE_T264C3a.md, test_T264C3a.py, TEST_T264C3a.txt, ce README.
Compilation à effectuer :
```
lake build
lake env lean T264C3aCheck.lean
python3 -I test_T264C3a.py
```
Puis leanchecker sur les deux nouveaux modules, inspection des axiomes et comparaison des sources historiques. Aucune compilation Lean réalisée dans cet environnement. Les candidats peuvent nécessiter des corrections d'API ou de tactiques. La preuve du produit infini est papier seulement ; le lot contient le pont fini et la borne de Rankin à deux coupures. L'amont reste épinglé et inchangé, les adaptations sont attribuées dans HorizonSingularBridge.lean.
