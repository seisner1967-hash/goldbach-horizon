# T263-F2 — candidat

Base : Horizon_T263F1_compile.zip (audits historiques inclus). Les sources historiques sont inchangées, seul lakefile.toml est étendu. 14 nouveaux théorèmes, non compilés ici. Aucun nouvel axiome déclaré. 

```
lake build
lake env lean T263F2Check.lean
python test_T263F2.py
```

Rejouer aussi `leanchecker` sur HorizonBlockAssembly, HorizonFrequencyPrachar et HorizonSmoothEnergy selon la procédure d'audit précédente. Vérifier l'absence de sorryAx. Voir NOTE_T263F2.md et TEST_T263F2.txt. Les 152 théorèmes de la base sont certifiés selon le journal fourni, pas par une nouvelle exécution locale. Le raccord à la réflexion n'est établi que sur papier dans la note.
