# T264-C1 candidat
- Base certifiée selon les journaux : 263 déclarations + corollaire d'audit.
- Nouveau module : HorizonChannelMain.lean (13 théorèmes candidats).
- Compilation à effectuer : `lake build`, `lake env lean T264C1Check.lean`, puis leanchecker sur le nouveau module selon la procédure habituelle.
- Tests exacts : `python3 -I test_T264C1.py` (sortie TEST_T264C1.txt).
- Les résultats asymptotiques de NOTE_T264C1.md sont des arguments papier, non des certifications Lean. Les APIs et tactiques nouvelles doivent être vérifiées au compilateur.
