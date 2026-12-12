# T263-F3 candidat
Base : T263-F2 compilée par l'auditeur. Seul lakefile.toml est étendu ; tous les fichiers historiques sont conservés. Les deux nouveaux modules totalisent dix déclarations candidates, non compilées ici.

```sh
lake build
lake env lean T263F3Check.lean
python test_T263F3.py
```
Vérifier ensuite le rejeu noyau des deux modules nouveaux et les axiomes. Les tests Python sont des régressions indépendantes (entiers exacts et flottants explicitement signalés), pas des preuves de Prachar ni des certificats Lean. Voir NOTE_T263F3.md pour la séparation fini/asymptotique.
