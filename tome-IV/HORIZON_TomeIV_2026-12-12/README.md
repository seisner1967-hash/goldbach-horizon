> **Mise à jour du 10/12/2026 (contre-audit)** : `HorizonRamanujanTail.lean` compile avec Lean 4.36.0 et Mathlib fc4f59e5 après deux corrections ponctuelles, sans changement d'énoncé (`CORRECTIONS_T262R.patch`). Les 8 nouvelles déclarations ne dépendent que de `propext`, `Classical.choice` et `Quot.sound` ; journal dans `COMPILATION_T262R.txt`. La mention « non compilé » ci-dessous ne vaut que pour la version d'origine.

# HORIZON — T262-R (candidat)

Base : archive `Horizon_Jalon_Mathlib_compile.zip` fournie le 10 décembre 2026.
Les six modules historiques, AuditCheck.lean, lean-toolchain et lake-manifest.json sont conservés octet pour octet. Le journal COMPILATION.txt et CORRECTIONS.patch concernent UNIQUEMENT cette base historique compilée, pas les ajouts.

## Nouveaux fichiers
- `HorizonRamanujanTail.lean` : définition classique des sommes de Ramanujan, changement de module, regroupement par dénominateur, spécialisation Möbius/totient et identité normalisée exacte.
- `T262Check.lean` : contrôle des axiomes des nouvelles déclarations.
- `test_tail_exact.py` et `TEST_T262R.txt` : calcul indépendant en rationnels, sans dépendance Python externe.
- `lakefile.toml` : ajoute les deux nouveaux modules aux racines de la bibliothèque, sans changer la dépendance Mathlib.

## Compilation à effectuer sur l'environnement de l'audit

```sh
lake exe cache get
lake build
lake env lean T262Check.lean
python test_tail_exact.py
```

Conserver Lean 4.36.0 et Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Le manifeste original est conservé. Ne pas lancer `lake update` si le manifeste suffit.

Les ajouts n'ont pas été compilés ici : Lean/Lake absents. Les points à surveiller sont le rééchelonnement des caractères (`rw`/`push_cast`), le regroupement `Finset.sum_finset_product`, et la conversion de la norme complexe en valeur absolue réelle (`Complex.norm_real`, `sq_abs`). Les déclarations sont des candidats et peuvent nécessiter des corrections de tactiques. Le journal historique ne certifie pas les nouvelles déclarations.

## Résultat visé
Pour m>0, la moyenne des carrés des valeurs de la queue des diviseurs d|m, d>D, pondérés par mu(d)/phi(d), vaut exactement la somme mu(d)^2/phi(d) sur les mêmes diviseurs. L'identité découle du Parseval indexé déjà compilé et de phi(d) numérateurs réduits. La majoration asymptotique uniforme de delta, Prachar et les étapes T263–T265 restent à formaliser. Aucun nouveau postulat analytique n'est introduit.
