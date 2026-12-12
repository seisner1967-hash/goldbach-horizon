# T264-D2 — candidat

Base : Horizon_T264D1_compile.zip. Lean 4.36.0, Mathlib épinglé inchangé.
Nouveaux modules : HorizonPopulationFreeze (15 théorèmes), HorizonWindowEnergy (12 théorèmes), T264D2Check (contrôle des axiomes). 27 candidats, aucun nouveau théorème certifié localement. Lean et Lake ne sont pas disponibles dans l'environnement de rédaction.

Commandes de contre-audit :

    lake build
    lake env lean T264D2Check.lean
    python3 -I test_T264D2.py

Rejouer leanchecker sur les deux nouveaux modules selon le protocole précédent. Les tests exacts ne remplacent pas la compilation. Voir NOTE_T264D2.md pour les hypothèses et les étapes restantes.
