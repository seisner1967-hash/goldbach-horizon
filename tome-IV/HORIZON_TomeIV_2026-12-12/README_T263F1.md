# HORIZON T263-F1 — candidat

Base certifiée selon le journal de l'audit : 130 théorèmes publics + corollaire d'audit. Deux nouveaux modules (22 théorèmes candidats), sans compilation locale. Si tous sont acceptés, 152 théorèmes publics selon la convention de comptage historique.

    lake build
    lake env lean T263F1Check.lean
    python test_T263F1.py

Voir NOTE_T263F1.md pour la preuve papier, les hypothèses, et les raccords qui restent à formaliser. Les anciens README et journaux sont historiques. Le manifeste et l'amont restent inchangés.
