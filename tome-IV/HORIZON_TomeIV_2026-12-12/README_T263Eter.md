# HORIZON — T263-E ter

Archive cumulative à partir de T263-E bis compilé. Le seul fichier historique
modifié est lakefile.toml (deux racines ajoutées). Le manifeste reste identique.
Le fichier upstream/ est conservé hors des racines.

Depuis la racine :

```
lake exe cache get
lake build
lake env lean T263EterCheck.lean
python test_T263Eter.py
```

Les sept déclarations nouvelles sont candidates ; vérifier les diagnostics
et les axiomes avant de les intégrer au registre certifié.
Voir NOTE_T263Eter.md pour le détail des preuves papier et des obligations restantes.
