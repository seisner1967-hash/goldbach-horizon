# T265-B0 (candidat)
Base inchangée sauf ajout de trois racines dans lakefile.toml. 15 théorèmes candidats dans HorizonDensitySlices et HorizonDenseTranslate. Le compteur passerait à 472 après audit intégral.

    lake build
    lake env lean T265B0Check.lean
    python3 -I test_T265B0.py

Rejouer leanchecker pour HorizonDensitySlices et HorizonDenseTranslate. Examiner en particulier les API de somme de produits, l'injectivité Set.InjOn et le cast du réancrage. Ne pas attribuer une certification noyau aux tests Python. Voir NOTE_T265B0.md pour la route structurelle et les obligations restantes.
