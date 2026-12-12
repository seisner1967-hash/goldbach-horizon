# T264-C2d — candidat

Archive cumulative issue de T264-C2c compilé. Ajouts : HorizonUniformDerivatives.lean, T264C2dCheck.lean, note, README, test et journal de test. lakefile.toml étendu seulement. Les sources historiques et la source amont sont conservées.

```sh
lake build
lake env lean T264C2dCheck.lean
python3 -I test_T264C2d.py
```

Rejouer le noyau pour HorizonUniformDerivatives avec la procédure leanchecker habituelle et contrôler les axiomes des douze déclarations. Aucune compilation locale n'a été effectuée. Le test Python est exact mais n'est pas une preuve Lean.
