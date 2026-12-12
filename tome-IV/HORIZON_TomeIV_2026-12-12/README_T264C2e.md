# T264-C2e — candidat cumulatif

Base : Horizon_T264C2d_compile.zip, journal d'audit fourni. Les deux nouveaux modules et le fichier de vérification sont ajoutés aux racines, sans modifier les sources historiques. Lean/Lake ne sont pas installés dans le conteneur de livraison.

```sh
lake build
lake env lean T264C2eCheck.lean
python3 -I test_T264C2e.py
```

Rejouer `leanchecker` sur HorizonSharpWindow et HorizonSharpPrime selon la procédure d'audit cumulative. Contrôler spécialement les réécritures de `tsum_eq_sum`, les casts de quotients entiers, la réindexation par `sum_bij'` et la spécialisation de `abel_monotone_le`. Les 17 théorèmes sont non compilés ici. La NOTE distingue les résultats candidats et la suite sur papier ; en particulier l'agrégation des semipremiers n'est pas encore formalisée.
