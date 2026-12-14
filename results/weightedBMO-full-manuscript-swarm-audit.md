# Full-manuscript swarm audit and repair record

## Scope and outcome

- **Audited frozen source:** `paper/src/weightedBMO.tex` at commit `56b4902`, SHA-256 `00ebfe214cb74576a9b91010020ace490e3d2ba80906d07c1940b863a287b7b4`.
- **Swarm:** `smxmomx92`, twelve members, `deepseek/deepseek-v4.1-flash`, maximum reasoning effort.
- **Coverage:** optional/discrete sharp weights, weighted BMO and John–Nirenberg, sharp tails and moments, continuous time, martingale consequences, weighted VMO, the projected appendix, and global logical dependencies.
- **Referee outcome:** all twelve reports were read and judged, with available checks rerun where useful. Reports ended accepted, but several were accepted only for specific verified findings and not for their blanket conclusions or their suggested repairs.

The most important false display was the third VMO moment estimate. It has been replaced and proved. The other substantial outcomes were proof-coverage failures, inconsistent ancillary claims, and omitted hypotheses/conventions, not counterexamples to the main optional sharp-weight theorem or the sharp-tail theorem.

## Main mathematical repairs

1. **False VMO moment display.**
   The old bound used one constant `C_p`, independent of `m`. Brownian motion with `phi=1`, `p=2` has `rho_{s,t}<=(t-s)^{1/2}` and `w<=1`, whereas
   `E|W_1|^{2k}=(2k-1)!! = binomial(2k,k) k!/2^k`,
   so `(2k-1)!!/k! = binomial(2k,k)/2^k -> infinity`. Thus no constant `C_2` can work. Markov optimisation and layer cake give the corrected form
   `C_p^m Gamma(m/p'+1) w_{s,tau}^{m/p}`, now labelled `est.phi2mom`.
   The greedy partition now uses threshold `e^{-3(1+delta)}` followed by `delta -> 0`, avoiding an unjustified exact-endpoint inference. The control proof uses the actual four-step variation argument in Lê, arXiv:2210.15736v2, Proposition 3.3, not a false reduction to 1-variation. The `p=1` pathwise bound now follows by optimising the exponential estimate and noting `log M<1`, followed by the required simultaneous-approximation argument.

2. **Broken intermediate step in `cor.mono`.**
   The old termwise estimate `E_q(U_T-U_{q-})<=2K'` and its consequence `U^sharp<=2K'` are false: jump size is not controlled by the conditional-mean budget. Independent exact counterexamples were supplied by m3, m5, m7 and m12. Only the conditional estimate
   `E_t U^sharp((t,T]) <= K' + beta^U_t <= 2K'`
   is needed, and it follows from the already proved pointwise bound `U^sharp<=K'+U_T-U_t`. The statement of `cor.mono` is preserved and its proof now uses that correct bound.

3. **Continuous time.**
   The shift `u -> u-1` in `rmk.contlimits(i)` now applies only to the tail bounds, not to every moment estimate of `prop.cont`: deterministic `X_t=Kt/T` gives `Z=1`, contradicting the proposed shifted strict mean bound. The compensator calculation now includes an explicit decomposition into an `x`-integrable predictable part and a predictable remainder. Predictable-compensator uniqueness, size-weighted total-mass terminology, and the realised-budget/known-in-advance distinction were made explicit.

4. **Stopping-time versions and projection.**
   `rmk.stoppedweights` now proves `B_S=E_SZ_S` for decreasing right-continuous terminal variables by dyadic approximation, conditional dominated convergence and the downward martingale theorem. The projected BMO construction explicitly uses conditional Fatou along rationals avoiding jumps. The Cox-process fallback now acknowledges the integrability hypothesis of the projected sharp functional and offers the optional theorem when that hypothesis is unavailable.

5. **Other proof and consistency repairs.**
   - Uniform exponential John–Nirenberg estimate uses one global mesh; `est.jnweight2` now correctly implies `ineq.JNweighted`.
   - The fixed-lambda estimate, Laplace/moment details, domain `u>=e` in `cor.second`, and Poisson integer-threshold/changing-measure heuristics were clarified.
   - The dual-Doob truncation, discrete step embedding, zero-weight regularisation, initial-time conventions and the discrete martingale's extra initial exponential factor were added.
   - Quantifier scopes, `X_{0-}`, `H_0`, finite-horizon extension, PDF metadata, dyadic constants and projected-versus-optional framing were repaired.

## Referee reversals and rejected claims

- **The alleged missing factor `m` in `cor.moments` was a referee error.** m6/d2 and m9/d9 both placed the layer-cake prefactor inside the integral. m4/d5 supplied the correct reading and direct proof:
  `u^{m-1}e^{-ux_u}=u^{-1}e^{m log u-ux_u} <= e^{V(m)}/u`.
  The original integral and tail bounds were restored, with this derivation added to prevent ambiguity. The earlier coordinator acceptance of the incorrect finding is explicitly retracted.
- **A proposed compensator counterexample was rejected.** m12/d11 computed only `m*g(x)` and omitted the no-jump atom `(1-m)g(0)`. Including that atom gives exactly `(1+lambda Delta B_s) e^{-lambda Delta B_s}-1`. This was verified symbolically and numerically; the manuscript's compensator formula was not changed to the suggested incorrect alternative.
- **A proposed VMO continuity shortcut was rejected.** Its use of `sum rho` confused 1-variation with finite `p`-variation. The correct companion-paper argument was checked from the primary source and used instead.
- Apparent blanket claims that there were no false numbered statements were not accepted where they conflicted with the Brownian counterexample. Numerical overflow, NaNs and script-path failures were not treated as evidence for or against a theorem.

## Final verification

- **Final source SHA-256:** `54160137cf2872ce6f62a9f139b485568df96d0768ef60044a7f865f51956082`.
- **Sanitised local build:** `.scratch/full-manuscript-final-build/weightedBMO.pdf`, **44 pages**, **0 LaTeX errors**, **0 citation failures**, **0 undefined references**; 5 overfull and 2 underfull boxes remain.
- **Static checks:** 128 labels, 350 reference commands, no duplicate or missing labels; theorem environments balanced; whitespace check passes.
- **Selected successful reruns:** 7000 exact weighted-JN finite models; 300,000 optional/discrete paths; 1.2 million compound-Poisson paths; high-precision saddle, tail, moment and table calculations; exact Brownian/Gaussian and revealed-jump counterexamples.
- The external argument for the VMO control was checked directly against arXiv:2210.15736v2. No fresh Lean verification or comprehensive novelty/literature review is claimed.
- These follow-up manuscript edits and this report are **uncommitted**; unrelated working-tree files were left untouched.
