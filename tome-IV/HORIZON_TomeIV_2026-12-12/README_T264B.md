# HORIZON — T264-B, candidat

Base: Horizon_T264A_compile.zip. Seul lakefile.toml est modifié dans les fichiers historiques.
Le module amont épinglé (Apache-2.0, upstream/ORIGIN.txt) est maintenant importé par
HorizonLogArcs.lean, qui conserve les logarithmes et ne suppose GRH que pour les caractères primitifs.
Quatre déclarations candidates: additive_dirichlet_arc_log_bound, rational_arc_log_error,
totient_ratio_log, minor_profile_log. Voir NOTE_T264B.md pour les étapes suivantes sur papier.

```sh
lake build
lake env lean T264BCheck.lean
lake env leanchecker HorizonLogArcs
python test_T264B.py
```
Adapter la commande leanchecker à l'installation de l'auditeur si nécessaire;
rejouer aussi upstream.GrhGoldbachExceptionDensity pour le nouveau graphe de dépendances.
Pas de compilation Lean réalisée dans l'environnement auteur. Les tests numériques ne sont pas des preuves.
