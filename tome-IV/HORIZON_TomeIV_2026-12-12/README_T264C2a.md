# HORIZON — T264-C2a, candidat

Base intacte : Horizon_T264C1_compile.zip. Seul lakefile.toml est étendu. Les journaux historiques sont conservés ; ils ne certifient pas les nouveaux modules. La source upstream est inchangée.

Six théorèmes candidats, à compiler dans l'environnement Lean 4.36.0 / Mathlib fc4f59e5.

```
lake build
lake env lean T264C2aCheck.lean
python3 -I test_T264C2a.py
```

Le test Python contrôle des identités finies et des majorations rationnelles, pas la borne de GRH ou l'analyse du mollificateur. Voir NOTE_T264C2a.md pour la preuve papier et les obligations non closes. Rejouer le noyau sur HorizonProgressionSmooth après compilation.
