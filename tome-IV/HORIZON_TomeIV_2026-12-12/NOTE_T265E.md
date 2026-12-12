# T265-E — Passage aux exceptions ordinaires de Goldbach

**Contre-audit reçu : T265-E compilé sans correction.** Base T265-B2 + D2 : 567 déclarations ; huit nouvelles déclarations certifiées selon COMPILATION_T265E.txt, total 575 (hors audits). Aucune modification de leur énoncé. Cette révision documentaire ne recompile pas Lean. La PNT est importée de Mathlib, et non ajoutée aux hypothèses.

## 1. Définition indépendante

`GoldbachException N := Even N ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N`.
`exceptions X` filtre l'intervalle entier `(X,2X]` avec cette proposition. Les petits entiers 0 et 2 ne sont pas exclus du prédicat ; ils disparaissent dans l'énoncé asymptotique. Pour tout membre de la population centrale première, p ≤ N. Si N est une exception, N−p n'est pas premier, donc chaque theta(N−p) vaut zéro et signal prime N = 0.

## 2. Masse centrale, sans nouvelle hypothèse

Dans Mathlib au commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842, `Mathlib/NumberTheory/LSeries/WeakPNT.lean`, le théorème `Chebyshev.tendsto_theta_div_atTop` exprime theta(x)/x → 1. La différence theta(2N/3)−theta(N/3) est la somme des log p sur N/3 < p ≤ 2N/3. Ce sous-ensemble est contenu dans le `central N` historique, même quand N est divisible par 3. Les poids sont non négatifs. Pour N assez grand, theta(2N/3) ≥ (19/20)(2N/3), theta(N/3) ≤ (21/20)(N/3). Leur différence est au moins 17N/60 > N/4. La somme centrale est au plus mass prime N × log N, donc mass prime N ≥ N/(4 log N).

Le code utilise des parties entières et l'inclusion d'ensembles finis, puis le filtre atTop pour le passage éventuel. La minoration est inconditionnelle.

Source : https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/WeakPNT.lean

## 3. Inclusion stricte, tout A > 1

Pour X < N ≤ 2X et X ≥ 2, log N ≤ 2 log X. Pour X assez grand la masse est donc au moins X/(8 log X). Puisque (log X)^(A−1) → ∞, elle dépasse strictement X/(log X)^A. Avec singularSeries_ge_one, mass ≥ 0 et signal = 0, |residual| = singularSeries(N) mass ≥ mass. La condition stricte de `bad` est satisfaite, ainsi que Even N et la fenêtre historique. Ainsi `exceptions X ⊆ bad singularSeries A Channel.prime X ⊆ badBoth singularSeries A X` éventuellement.

## 4. Conclusion dyadique

Appliquer `QuantitativeTarget singularSeries` à A=2. Monotonie du cardinal et seuil max des deux seuils éventuels. Pour chaque 0<β<1/5, il existe C>0 et X₀ tels que pour tout entier X≥X₀ :

`(exceptions X).card ≤ C sqrt(X) exp(−(log X)^β)`.

Le théorème `dyadic_goldbach_of_published_inputs` prend explicitement les quatre antécédents de B2+D2. Il n'en décharge aucun. `dyadic_of_target` est le raccord inconditionnel depuis la cible historique, au sens où aucune hypothèse analytique supplémentaire n'est introduite. Ni la version cumulée ni l'exposant limite β=1/5 ne sont revendiqués. L'énoncé ne prouve pas Goldbach, et ne revendique pas de priorité ou de record bibliographique.

## 5. Vérifications et périmètre

`test_T265E.py` teste les fenêtres, les implications combinatoires (dont des masques synthétiques pour éviter la vacuité sur les petites valeurs), la marge PNT en arithmétique rationnelle et les comparaisons scalaires pour des exposants entiers. La PNT, les puissances réelles et les limites ne sont pas prouvées par ces tests. `T265ECheck.lean` imprime le type final, les quatre interfaces et les axiomes de la PNT et des huit théorèmes. Le contre-audit du 11 décembre rapporte 18 498 tâches réussies, huit déclarations sur les axiomes standards, leanchecker code 0 et sortie Python identique. Ce dernier test a été rejoué dans le présent environnement. Un lecteur indépendant doit contrôler les interfaces et le sens des définitions, pas seulement la liste des axiomes.

## 6. Positionnement bibliographique (12 décembre 2026)

Le résultat dyadique est désormais certifié selon le journal, mais il ne peut revendiquer ni priorité, ni record. Aquila annonce β < 1/4 ; Alpha Squared Labs annonce la borne cumulée 69/200+ε, avec un raccord à GRH dans la version actuelle ; Droll annonce θ > 29/225 et publie une instance sans hypothèse dans son dépôt. Pour ces résultats Goldbach externes, aucune recompilation indépendante n'a été effectuée ici. Le contrôle de GRH par Sutherland (MIT) est, lui, documenté indépendamment. Voir `revision_2026-12-12/ETAT_ART_ET_AUDIT.md`.

La base de confiance sémantique compte 16 constantes selon `AUDIT_BaseConfiance_T265E.lean` et le journal. Ce n'est pas un audit exhaustif de la preuve. Les trois interfaces publiées doivent rester explicites jusqu'à leur décharge, et le raccord GRH nécessite un portage dans un environnement commun.
