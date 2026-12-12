# T264-D3 — candidat

Base : Horizon_T264D2_compile.zip. Tous les fichiers historiques sont conservés à l'octet près, sauf lakefile.toml (trois racines ajoutées). Nouveaux fichiers : HorizonGridFreeze.lean, HorizonCompactReflection.lean, T264D3Check.lean, NOTE_T264D3.md, README_T264D3.md, test_T264D3.py, TEST_T264D3.txt.

Sur l'environnement épinglé :

```
lake build
lake env lean T264D3Check.lean
python3 -I test_T264D3.py
```

Rejouer leanchecker sur HorizonGridFreeze et HorizonCompactReflection conformément à la procédure précédente. Vérifier que les 10 théorèmes n'utilisent que les axiomes standards. Ne pas inclure les nouveaux candidats au compteur certifié avant audit.

J reste symbolique. Le théorème global utilise PrimitiveGRH ; la réflexion locale utilise PracharReducedPrefix. Les prémisses de budgets numériques sont explicites. Voir la NOTE pour les conversions et les obligations combinatoires encore ouvertes.
