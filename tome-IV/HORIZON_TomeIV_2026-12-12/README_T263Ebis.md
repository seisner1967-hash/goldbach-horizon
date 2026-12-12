# T263-E bis

Dans le dossier extrait, avec Lean 4.36.0 et le manifeste inchangé :

```sh
lake exe cache get
lake build
lake env lean T263EbisCheck.lean
python test_T263Ebis.py
```

Les sept déclarations nouvelles restent candidates. Les fichiers historiques et leurs journaux ne doivent pas être considérés comme des preuves de compilation de ces nouveaux fichiers. Voir NOTE_T263Ebis.md.
