# T263-B — candidat cumulatif

Extraire l'archive dans un dossier séparé. Base historique : `Horizon_T263A_compile.zip`. La configuration Lake seule est étendue aux nouveaux modules ; les sources Lean historiques et le manifeste restent intacts.

Ordre conseillé (après `lake exe cache get` si nécessaire) :

```sh
lake build HorizonRamanujanCoprime
lake build HorizonPracharInterface
lake build HorizonStrideModel
lake build
lake env lean T263BCheck.lean
python test_T263B.py
```

Selon la résolution des cibles Lake, utiliser `lake env lean HorizonRamanujanCoprime.lean` après compilation de ses imports. Le fichier `T263BCheck.lean` interroge les axiomes des 12 déclarations publiques nouvelles. `prachar_at_scale` n'est qu'une élimination de l'hypothèse ; elle ne prouve pas Prachar.

Aucun résultat nouveau n'a été compilé ici. Les fichiers de journal historiques concernent T263-A et les étapes précédentes seulement. Voir NOTE_T263B.md pour les démonstrations papier, les obligations restantes et la source amont.
