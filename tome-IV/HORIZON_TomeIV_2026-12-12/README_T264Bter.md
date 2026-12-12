# T264-B ter — candidat
Base historique : Horizon_T264Bbis_compile.zip. Cinq nouveaux modules, 28 déclarations candidates. Le fichier amont reste inchangé. Seul lakefile.toml est étendu parmi les fichiers historiques.

```
lake build
lake env lean T264BterCheck.lean
python3 -I test_T264Bter.py
```
Rejouer leanchecker sur HorizonArcKernel, HorizonArcGeometry, HorizonArcModelBound, HorizonCompactWeight, HorizonProfileBridge. Les modules ne sont pas compilés dans l'environnement de rédaction. Voir NOTE_T264Bter.md pour les obligations restantes et les résultats papier.
