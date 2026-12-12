# T265-C — candidat

Base T265-A4 compilée. Les fichiers historiques sont préservés, sauf ajout de trois racines dans lakefile.toml.

Contrôle demandé (Lean 4.36.0, Mathlib épinglé dans le manifeste) :

```
lake build
lake env lean T265CCheck.lean
python3 -I test_T265C.py
```

Rejeu du noyau : HorizonFinalGrowth et HorizonQuantitativeTarget. Vérifier l'énoncé élaboré de quantitativeTarget_of_inputs, en particulier les quatre antécédents et la cible historique. Compteur proposé : 533+6=539 uniquement après compilation réussie. Pas de compilation locale. Voir NOTE_T265C.md.
