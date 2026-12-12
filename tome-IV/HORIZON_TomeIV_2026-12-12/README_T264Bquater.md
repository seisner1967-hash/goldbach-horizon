# T264-B quater — candidat

Exécuter depuis la racine du projet (Lean 4.36.0, Mathlib fc4f59e5) :

```
lake build
lake env lean T264BquaterCheck.lean
python3 -I test_T264Bquater.py
```

Rejouer `leanchecker` sur HorizonUniformSpectrum et HorizonWeightLocal selon la procédure des journaux précédents. Les journaux inclus concernent uniquement les versions historiques. Ce candidat n'a pas été compilé par son auteur. Contrôler les 19 déclarations du fichier Check ; notamment les lemmes de signe sur AddCircle, les casts de `Real.exp_nat_mul`, la sommabilité et `LipschitzWith.dist_le_mul`. Le module source amont est inchangé.
