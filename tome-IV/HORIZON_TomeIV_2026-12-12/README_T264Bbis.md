# HORIZON — T264-B bis (candidat)

Base : Horizon_T264B_compile.zip, 197 déclarations certifiées selon le journal fourni.
Nouveaux modules : HorizonFareyBins.lean, HorizonDampedModel.lean,
HorizonSchwartzTransfer.lean. 19 théorèmes candidats. L'archive historique est
préservée, sauf ajout de racines à lakefile.toml.

Compiler depuis la racine de l'archive :
```
lake build
lake env lean T264BbisCheck.lean
python3 -I test_T264Bbis.py
```
Rejeu leanchecker sur les trois nouveaux modules, puis inspection des 19 listes
d'axiomes. Les anciens journaux restent historiques, ils ne certifient pas ces
nouvelles preuves. Voir NOTE_T264Bbis.md pour les obligations non encore codées.
