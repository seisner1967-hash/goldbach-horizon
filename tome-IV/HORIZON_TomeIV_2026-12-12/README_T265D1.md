# HORIZON T265-D1 (candidat)
Archive cumulative de T265-C compilé. 12 nouveaux théorèmes candidats, deux modules; pas de compilation locale disponible.

- HorizonPracharBridge.lean : raccord fini de l'échantillonnage.
- HorizonPracharIntegral.lean : raccord à l'intégrale publiée.
- T265D1Check.lean : contrôle des axiomes à effectuer.
- NOTE_T265D1.md : preuve sur papier, sources, statut exact et limites.
- test_T265D1.py : diagnostics Python/NumPy, partie exacte et partie float64 séparées.
- TEST_T265D1.txt : sortie réellement obtenue ici.

Commandes dans l'environnement Lean 4.36.0 / Mathlib épinglé:

```
lake build
lake env lean T265D1Check.lean
OPENBLAS_NUM_THREADS=1 python3 -I test_T265D1.py
```

Rejeu du noyau : HorizonPracharBridge et HorizonPracharIntegral. Les nouvelles interfaces sont des Prop et non des axiomes. La preuve GRH seule par le noyau n'est pas encore obtenue.
