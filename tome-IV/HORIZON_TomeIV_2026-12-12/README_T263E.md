# T263-E — candidat

Dérivé de l'archive compilée T263-D bis. Les trois nouveaux modules sont `HorizonPrefixAssembly.lean`, `HorizonFullModelNorm.lean`, `HorizonDyadicCover.lean`. Voir `NOTE_T263E.md` pour les énoncés et le statut. Le fichier `T263ECheck.lean` imprime les dépendances axiomatiques des 17 nouvelles déclarations.

Reproduire avec la toolchain et le manifeste existants :

```
lake exe cache get
lake build
lake env lean T263ECheck.lean
python test_T263E.py
```

Lean n'est pas disponible dans l'environnement de livraison; ces commandes n'ont pas été exécutées ici (hors script Python). La compilation réussie des modules historiques est documentée dans les journaux reçus. Ne pas déclarer les 17 nouveaux théorèmes certifiés avant compilation et rejeu noyau. Prachar reste un paramètre explicite; la borne asymptotique du budget des puissances propres reste à formaliser.
