# Maximal inequalities and weighted BMO processes in Lean

The references below use the numbering printed in the PDF compiled from [the revised manuscript](paper/src/weightedBMO.tex). References marked “arXiv v3” use the [earlier PDF](paper/2211.15550v3.pdf).

## Revised manuscript coverage

| Manuscript | Lean |
|---|---|
| Equation (1.1) and Lemma 2.1 (good-λ inequality) | `goodLambdaConstant` gives `p * c_p`, `jnExponentialBound` gives the revised exponential bound, and `goodLambda_eLpNorm_le` proves the good-λ estimate. |
| Definition 1.5 (weighted BMO) | `StoppedOscillationBound` tests the normalized increment on every initial event, with the interval weight supremum in the denominator. `oscillationModulus` and `tendsto_meshOscillation` give the local modulus and small-scale limit. |
| Theorem 1.6, equations (1.16) and (1.17) | `real_weighted_maximal_moments` and `real_interval_moments` prove the event-tested moments for increments from the current value at the initial time. The conditional unnormalized form `weightedBMO_conditional_maximal_moments` assumes an integrable weight moment and the initial-weight hypothesis. |
| Theorem 1.6, single-interval exponential bound | `real_interval_exponential` uses the normalized first-crossing tail and proves the stated `jnExponentialBound` for `rate * c < exp (−1)`, where `c` is a stopped oscillation bound. |
| Theorem 1.6, equation (1.18) | `weightedBMO_exponential_of_stopped_bound` gives the uniform conditional estimate at the strict radius `rate * κ < exp (−1)`. This includes every positive rate when `κ = 0`. |
| Theorem 1.1, equation (1.5) and its terminal specialization | `optionalSharpWeight_eq_max` and `optionalSharpWeight_terminal` use the supplied right-limit identity and bounded paths. |
| Lemma 2.2 (joint optional version) | `joint_optional_pair_of_approximations` constructs and identifies the joint optional limits from uniformly Cauchy optional approximations and integrable stopped projection data. Deriving those inputs for general metric-valued RCLL processes remains open. |
| Theorem 1.2, equations (1.11)–(1.14) | `discreteSharp` proves all four estimates with the manuscript’s running weight, conditional distance oscillations, and exponent ranges. The reverse estimate (1.14) has factor `(2p-1)/(p-1)`. |
| Theorem 1.6, sharpness and endpoint failure for (1.18) | `compactWaiting_endpoint_failure` gives a compact waiting model with small-scale modulus exp(−1) and an infinite exponential moment at rate one. The model uses a right-continuous waiting filtration. |
| Theorem 1.1, equations (1.6)–(1.9) | `optionalSharp_stopped_bound` derives the bound of two from supplied integrable stopped conditional means. `optionalSharp_upper`, `optionalSharp_normalized_estimates`, and `optionalSharp_reverse` give the revised constants for a running weight. The reverse estimate (1.9) has factor `(2p-1)/(p-1)` and assumes the simultaneous domination obtained via the optional section theorem. |
| Theorem 1.7(i)–(iii), equations (1.24)–(1.28), and Lemma 3.3 | `thm_sharp_value` and `thm_sharp_unique` prove the variational claim. `thm_sharp_upper` and `thm_sharp_upper_unbounded` give the finite-cap and unrestricted event-tested upper bounds in the unit-budget formulation with explicit integrability hypotheses. `twoPoint_poisson_le_PstarAllC` gives the Poisson point-mass lower bound. `sharpTail_unbounded_lower_asymptotic` and `sharpTail_bounded_log_asymptotic` prove the unrestricted prefactor and fixed-cap logarithmic asymptotics. |

The general joint optional-version construction, the usual augmentation of the endpoint filtration, the left-limit starting-value variants, and the full martingale and weighted VMO applications remain open in this library. The compensator argument following Proposition 3.13 transfers the discrete lower bounds to continuous time. That transfer and the general continuous-compensator extension remain open. Theorem A.1 has revised exponential and reverse estimates in (A.5) and (A.6) beyond those in the earlier `cor_maximaldagger` declaration.

## Earlier statements and supporting results

| Reference or supporting result | Lean declaration |
|---|---|
| Equation (1.1), coefficient `p * c_p` | `WeightedBMO.goodLambdaConstant` |
| Lemma 2.1 | `WeightedBMO.goodLambda_eLpNorm_le` |
| Finite-grid analogues of (1.16) and (1.17), unit oscillation bound | `WeightedBMO.grid_johnNirenberg` |
| Partitioned exponential bound on a finite grid | `WeightedBMO.grid_partition_exponential` |
| Initial-weight condition, equivalence with conditional expectations | `WeightedBMO.weightedBMOOn_iff_condExp` |
| Equation (1.16) on every initial event | `WeightedBMO.weightedBMO_maximal_moments` |
| Equation (1.16) in conditional expectation form | `WeightedBMO.weightedBMO_conditional_maximal_moments` |
| arXiv v3, equation (1.10), from the initial-weight condition | `WeightedBMO.weightedBMO_exponential` |
| Equation (1.17) from the stopped oscillation modulus | `WeightedBMO.real_interval_moments` |
| Moment-series exponential bound from (1.17) at the rate in arXiv v3, equation (1.10) | `WeightedBMO.conditional_exponential_of_interval_moments` |
| Single-interval exponential bound on a finite grid | `WeightedBMO.grid_exponential` |
| Doob's weak-type (1,1) maximal inequality | `WeightedBMO.submartingale_weak_type` |
| Doob's `L^p` maximal inequality, sharp constant `p/(p-1)` | `WeightedBMO.submartingale_eLpNorm_maximal_le` |
| arXiv v3, BMO step for Theorem 1.1 | `WeightedBMO.weightedBMOOfSharpMaximal` |
| Step toward (A.3) with the sharp maximal function supplied | `WeightedBMO.sharpMaximal_eLpNorm_le` |
| Equation (A.3) with constant `2c_p p` under the stated hypotheses | `WeightedBMO.estUpperbound` |
| Earlier projected-normalizer estimates associated with Theorem A.1 | `WeightedBMO.cor_maximaldagger` |
| Equations (A.1) and (A.2), measurable and antitone right-open rational-grid supremum | `WeightedBMO.sharpMaximal` |
| arXiv v3, Doob step in the proof of Theorem 1.1 | `WeightedBMO.martingale_eLpNorm_maximal_le_of_terminal` |
| Continuous-time Doob step over `[0,T]`, sharp constant `p/(p-1)` | `WeightedBMO.eLpNorm_supOn_le` |
| arXiv v3, equation (1.6), upper bound | `WeightedBMO.estSmaximal_upper` |
| arXiv v3, equation (1.6), lower bound | `WeightedBMO.estSmaximal_lower` |
| Equation (A.4), normalized maximal function, uniform in `ε` | `WeightedBMO.estX2` |
| arXiv v3, equation (1.5), exponential form at rate `(2e³)⁻¹` | `WeightedBMO.estX3` |
| arXiv v3, equation (1.7), exponents `p < 1` | `WeightedBMO.estSmax01` |
| Global weak-type maximal inequality for nonnegative supermartingales | `WeightedBMO.supermartingale_max_le` |
| Its dyadic lift to `sup_{t∈[0,T]}` | `WeightedBMO.supermartingale_max_le_supOn` |
| The event-tested (setwise) weak-type inequality | `WeightedBMO.supermartingale_max_le_supOn_of_measurableSet_zero` |
| Kuhn's `L^p` maximal inequality, `p < 1` | `WeightedBMO.supermartingale_eLpNorm_intervalSup_le` |

Lemma 2.1 works on finite measure spaces, including probability spaces. It
uses measurable nonnegative real-valued functions and mathlib's extended
`eLpNorm`, so the statement covers all real exponents `p > 0` and needs no
moment finiteness assumption. The proof applies the layer-cake identity to
powers of scaled truncations, absorbs the finite truncated moment, and then
uses monotone convergence.

## Build and check

From this directory, with [Elan](https://github.com/leanprover/elan) installed,
run the following commands. The toolchain and mathlib revision are pinned.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

The last command checks that the published estimates use only Lean’s standard
axioms (`propext`, `Classical.choice`, and `Quot.sound`).

If `elan` is not installed, Lake falls back to the `lean` on `PATH`. Extracting
the pinned `lean-4.19.0-linux.tar.zst` release and putting its `bin` directory
first on `PATH` reproduces the build without `elan`.

## Doob's `L^p` maximal inequality

The earlier proof derives the maximal inequalities from the John--Nirenberg inequality (1.16) and
Doob's `L^p` maximal inequality with constant `m/(m-1)`. Mathlib has the
weak-type `(1,1)` inequality `MeasureTheory.maximal_ineq` but not its `L^p`
consequence, so `WeightedBMO/DoobMaximal.lean` supplies it for discrete-time
nonnegative submartingales on a finite measure space: for `p > 1`,

```
‖max_{k ≤ n} f k‖_p ≤ p/(p-1) ‖f n‖_p
```

(`submartingale_eLpNorm_maximal_le`, with the moment form
`submartingale_moment_maximal_le` that states
`∫ (max_{k ≤ n} f k)^p ≤ (p/(p-1))^p ∫ (f n)^p`) and the martingale
specialization `martingale_eLpNorm_maximal_le`. The proof computes the moment
by layer cake, integrates the weak-type bound over the level parameter
(Tonelli), evaluates the resulting one-dimensional power integral, and
concludes with Hölder's inequality. The weak-type inequality is restated as
`submartingale_weak_type` in the normalization used by the rest of the
argument.

## Earlier sharp maximal inequalities

Theorem 1.1 in arXiv v3 bounds the maximal function of `t ↦ d(X_0, X_t)` by
the sharp maximal function `X^♯`. Its proof has two steps beyond (1.16).

First, the path `V_t = d(X_a, X_t)` lies in weighted BMO with weight `2X^♯`.
The paper obtains this from the two estimates
`E_S d(X_U, X_T) ≤ E_S X^♯_{S,T}` and `E_S d(X_{S-}, X_T) ≤ E_S X^♯_{S,T}`
for stopping times `S ≤ U ≤ T`, the reverse triangle inequality, and the
monotonicity of the conditional mean. Instead of proving measurability of the
supremum over times (which needs an RCLL version of `t ↦ E_t X^♯_{t,T}`,
Dellacherie--Meyer II (2.9), not available in this environment),
`weightedBMOOfSharpMaximal` takes such a process `ψ` with those two domination
properties as a hypothesis and concludes `WeightedBMOOn … (2ψ) a T 1`.

Second, (1.16) applied to this weighted BMO process gives the maximal estimate
with the paper's constant. `sharpMaximal_eLpNorm_le` states it on every
initial event: the maximal function of `t ↦ d(X_a, X_t)` is bounded by
`goodLambdaConstant p = p c_p` times the `Lᵖ` seminorm of the supremum of the
weight `2ψ`.

Third, Doob's `L^p` maximal inequality (`WeightedBMO/DoobMaximal.lean`)
converts `‖sup_t E_t X^♯_{t,T}‖_p` into `p/(p-1) ‖X^♯_T‖_p`.
`martingale_eLpNorm_maximal_le_of_terminal` records that step for a
nonnegative martingale whose terminal value is a given `Ψ`; in the paper
`M_t = E_t X^♯_τ` and `Ψ = X^♯_τ`, which is `ℱ_τ`-measurable.
The continuous-time form of this step is `eLpNorm_supOn_le` in
`WeightedBMO/ContinuousDoob.lean`: for a nonnegative martingale `M` indexed by
`ℝ` and `p > 1`,

```
‖sup_{t∈[0,T]} M_t‖_p ≤ p/(p-1) ‖M_T‖_p
```

(`supOn` is the supremum over the dyadic grids of `[0,T]`; for right-continuous
paths `ofReal_le_supOn` shows it dominates every value on `[0,T]`).
Mathlib has optional sampling only in discrete time, so the argument runs the
first-passage inequality on each dyadic grid — where the sampled process is a
finite-time nonnegative martingale — and passes to the limit by monotone
convergence, which reproduces the continuous-time statement with the same
constant. The terminal-value form is `eLpNorm_supOn_le_of_terminal`.

The bridge between the two formulations is `ofReal_intervalSup_le_supOn`: the
interval supremum used by (1.16) is at most the dyadic supremum `supOn` used by
the Doob step, provided the dominating process is right-continuous.

`estSmaximal_upper` gives the upper bound in equation (1.6) of arXiv v3. The sharp maximal function `ψ` stays a
hypothesis, and the paper's weight `2ψ` must be dominated by a nonnegative
right-continuous martingale `M`:

```
‖sup_{t∈[0,T]} d(X_0, X_t)‖_p ≤ c_p p · p/(p-1) · ‖M_T‖_p ,  p > 1,
```

proved from the weighted BMO bound, (1.16) with the weight `2ψ`, and Doob's
step. Here `ψ_t = E_t X^♯_{t,T}` in the paper and `M = 2 E_· X^♯_T`, so
`M_T = 2 X^♯_T` and the constant is `2 c_p p²/(p-1)`, as printed in
(1.6) of arXiv v3.

`estSmaximal_lower` gives the lower bound in equation (1.6) of arXiv v3. There the one
extra hypothesis is the horizon step of the paper: the sharp maximal function
at `T` is dominated by the maximum of the path plus the maximum of a
nonnegative right-continuous martingale `N` with terminal value
`d(X_0, X_T)` — in the paper `X^♯_T ≤ sup_t d(X_0, X_t) + sup_t E_t d(X_0, X_T)`.
From it, the triangle inequality for `eLpNorm`, Doob's inequality for `N`,
and `d(X_0, X_T) ≤ sup_t d(X_0, X_t)` give

```
(p-1)/(2p-1) ‖Ψ‖_p ≤ ‖sup_{t∈[0,T]} d(X_0, X_t)‖_p ,  p > 1,
```

where `Ψ` is the horizon sharp maximal function (`X^♯_T` in the paper). `Ψ` is a
single random variable, not the terminal value of the weight `ψ`: in the paper
`ψ_T = E_T X^♯_{T,T} = E_T d(X_{T-}, X_T)`, which is strictly smaller than
`X^♯_T` in general.

So both inequalities of (1.6) of arXiv v3 are now stated end to end, each with the
sharp maximal function supplied as a hypothesis.

The general `weightedBMOOfSharpMaximal`/`estUpperbound` interface is deliberately
abstract.  For the first three estimates of the repaired theorem it is instantiated
with `sharpNormalizer B D`, not with the conditional expectation of the former
closed sharp supremum.  The terminal-martingale arguments for (1.6) of arXiv v3 remain a
separate application of the same generic interface.

## The normalized and exponential forms

`WeightedBMO/EstX2X3.lean` derives the earlier normalized forms in (1.4) and (1.5) of arXiv v3 using the normalized John–Nirenberg estimate (1.17). For every `ε > 0` and `p > 0`, `estX2` gives

```
‖sup_t d(X_0,X_t) / (ε + sup_{s≤t} ψ_s)‖_p ≤ 2 c_p p ‖1‖,
```

uniformly in `ε`: this is (1.17) applied with the weight `2ψ`, whose oscillation
modulus is at most `1`, and the pointwise bound `sup_{s≤t}(2ψ_s) = 2 sup_{s≤t} ψ_s`.
`estX3` is the exponential form

```
∫ exp(λ sup_t d(X_0,X_t)/(ε + sup_{s≤t} ψ_s)) ≤ M·μ(univ)   for λ ≤ (2e³)⁻¹,
```

with `M = exponentialBound`. It follows from `estX2` at integer moments:
dividing the maximal function by `2` brings the moment bound to exactly
`c_n n ‖1‖`, so the exponential series of `GridExponential.lean` applies, and
the factor `2` moves into the rate. The measurability needed there is the
right-continuity of the cumulative supremum `t ↦ sup_{s≤t} ψ_s`, proved as
`continuousWithinAt_intervalSup_cumul`.

## Earlier sharp maximal estimates below exponent one

`WeightedBMO/EstSmax01.lean` gives (1.7) of arXiv v3:

```
‖sup_{t∈[0,T]} d(X_0,X_t)‖_p ≤ 2 c_p p (1-p)^{-1/p} ‖E_0 X^♯_T‖_p ,  0 < p < 1.
```

It is the composition the paper describes: (1.3) of arXiv v3, which holds for
every exponent `p > 0` and bounds the path by `sup(2ψ)`, together with
`sup(2ψ) ≤ 2 sup ψ` and the `L^p` bound for the nonnegative supermartingale
`ψ` at exponent `p < 1`.

Kuhn's lemma — the `L^p` bound `‖sup_t ψ_t‖_p ≤ (1-p)^{-1/p} ‖ψ_0‖_p` for the
nonnegative supermartingale `ψ` at exponent `p < 1` — is proved, in
`WeightedBMO/Kuhn.lean`, for any nonnegative supermartingale with
right-continuous paths.  So the only hypothesis `estSmax01` makes about `ψ` is
`Supermartingale (fun t ω => ψ ω t) ℱ μ`.

What the sharp constant needs is the *event-tested* weak-type inequality

```
α μ({sup ψ > α} ∩ G) ≤ ∫_G ψ_0      for every G ∈ ℱ_0,
```

not the global form `α μ{sup ψ > α} ≤ ∫ ψ_0`: the global form only yields an
`L¹` bound (`‖sup ψ‖_p ≤ 2^{1/p} p (1-p)^{-1} ‖ψ_0‖₁`, from splitting the layer
cake at a level `τ`), and on a probability space `‖·‖_p ≤ ‖·‖₁`, so that is
strictly weaker than the bound in equation (1.7) of arXiv v3.  The naive repair — a generalised
Hölder inequality with the negative exponent `p/(p-1)` — is false.

The argument has three steps, all formalized:

* `WeightedBMO/SupermartingaleWeakType.lean` proves the event-tested form for a
  nonnegative supermartingale on a finite grid
  (`supermartingale_max_le_of_measurableSet_zero`): localise the process to
  `1_G · X`, which is again a supermartingale because `1_G` is `ℱ_0`-measurable
  and the filtration increases, and apply the global inequality to it.
* `WeightedBMO/SupermartingaleLift.lean` lifts it to the supremum over `[0,T]`
  (`supermartingale_max_le_supOn_of_measurableSet_zero`), running the
  discrete inequality on each dyadic grid; the localisation is done on the grid,
  where every sample time is nonnegative, since an event of `ℱ_0` need not be
  `ℱ_t`-measurable for `t < 0`.
* `WeightedBMO/Kuhn.lean` truncates.  In conditional form the tested inequality
  reads `α μ{sup ψ > α | ℱ_0} ≤ ψ_0` a.e. (`ae_le_of_setIntegral_le`), so the
  tail is `μ{t < sup ψ} ≤ ∫ min 1 (ψ_0/t)`; the layer cake
  `MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul`, Tonelli and the
  one-variable integral `∫_0^∞ t^{p-1} min (1, c/t) dt = c^p/(p(1-p))`
  (`lintegral_min_mul_rpow`) then give `∫ (sup ψ)^p ≤ (1-p)^{-1} ∫ ψ_0^p`
  (`lintegral_rpow_le_of_weak`), which is `(1-p)^{-1/p}` after taking `p`-th
  roots (`eLpNorm_le_of_lintegral_rpow_le`).

## The right-open sharp grid in Theorem A.1

`WeightedBMO/SharpMaximalProcess.lean` defines

```
Y_{t,τ} = sup_{q ∈ ℚ ∩ (t,τ]} E_q d(X_{q-}, X_τ)     (sharpMaximal)
D_t     = d(X_{t-},X_t)                              (jumpSize)
D^*_t   = sup_{s≤t} D_s                              (runningJumpMax)
B+D and 2(B+D)+ε                                     (sharpNormalizer, sharpWeight)
```

The lower endpoint is open deliberately. If `t_n ↓ t`, then
`Y_{t_n,τ} ↑ Y_{t,τ}`; monotone convergence therefore gives right-continuity of
`E B_t` for `B_t = E_t Y_{t,τ}`.  Together with antitonicity, this is the input to
Dellacherie--Meyer II (2.9), which supplies the RCLL version of `B` in the paper.
The right-open grid omits the current sharp term, so the weight restores the
running jump `D^*` separately.  It is `2(B+D^*)+ε`, and `B+D^*` is **not** asserted
to be a supermartingale.

`WeightedBMO/Theorem11.lean` applies the first three maximal estimates to
`sharpNormalizer B D`.  The arguments for (1.6) and (1.7) in arXiv v3 use
a separate terminal-martingale weight `ψ` and keep their original constants.
In particular, the initial value of the right-open `B` is not identified with the
terminal-sharp expectation appearing in (1.7) of arXiv v3.

The explicit RCLL and stopping-time domination properties remain hypotheses.
Mathlib does not provide the Dellacherie--Meyer modification or continuous-time
optional sampling needed to derive the full bundle from `X`.  Thus the code
records the repaired objects and proves the assembled inequalities from their
precise hypotheses; it does not claim a formal proof of the regularization step.
The guarded `#print axioms` checks in `Verify.lean` still cover the assembled
`cor_maximaldagger` and the measurable/antitone right-open grid.

## Finite-grid estimates

For a centered adapted path and positive adapted weight on times 0 through N,
the two estimates control its maximum and its maximum divided by the running
weight. Both use the exact coefficient from Lemma 2.1 and hold on every event
measurable at the initial time. The hypothesis `UnitGridOscillation` expresses
the unit oscillation bound by integration over events in the stopped σ-algebra.
The single-interval exponential estimate holds on every initial event E for
rates up to and including exp(−3). Its bound is M times the mass of E, with
convergence of the earlier series proved in `hasSum_exponentialBound`. For a deterministic partition with K blocks, the bound is M^K times the
mass of E when the rate times each block’s oscillation bound is at most
exp(−3). The block hypothesis uses the centered process divided by its
positive local bound.

## Moment-series exponential estimate

For a fixed interval [a,T], `conditional_exponential_of_interval_moments`
proves that the supremum over all starting times r of the conditional
essential supremum of exp(λ Z(r,T)) is finite. Its hypotheses specify a
measurable nonnegative interval maximum Z with the splitting inequality,
the event-tested integer moments of (1.17), and a locally bounded modulus ρ.
The small-scale modulus is the infimum of uniform upper bounds valid at
some positive mesh size. The rate condition includes λκ = exp(−3).
The proof uses convergence at exp(−5/2) to select a single mesh for every r.

The declaration `path_exponential_of_interval_moments` specializes this bound
to the actual normalized path maximum. For bounded right-continuous adapted
paths and positive weights, Lean proves the splitting law and measurability.
The measurability proof detects strict crossings at rational times or at the
right endpoint, so it also covers a jump at that endpoint.

## Initial-weight BMO estimates

`WeightedBMO.weightedBMO_exponential` proves the earlier exponential bound from the initial-weight
stopping-time inequality. It fixes an interval [a,T] and takes the supremum
over r in that interval. The filtration is right-continuous and the paths of
the process and its positive weight are càdlàg. The conclusion holds for
λκ ≤ exp(−3), including equality.

`WeightedBMOOn` encodes the stronger initial-weight condition.
for every pair of bounded stopping times S ≤ U and every event G known at S,
the integral of |V(U) − V(S−)| / φ(S) over G is at most B times its mass.
`oscillationModulus` uses the least such bound with the running weight on
[S,U] in the denominator. `tendsto_meshOscillation` identifies the
small-scale infimum with the paper's right-hand limit.

`real_interval_moments` proves (1.17) using first strict crossings in real
time, including terminal jumps. Their stopped increment controls the tail
by Lemma 2.1. The exponential estimate then follows by the partition and
conditional expectation arguments above.

For (1.16), the first crossings are of the unnormalized increment
|V(u) − V(r)|. The good-λ inequality uses the running weight over [r,T]
and the exact oscillation modulus, including the case where it is zero.
The event formulation allows infinite moments. The conditional
expectation formulation uses mathlib's real-valued conditional
expectation and assumes that the weight has a finite p-th moment.

`weightedBMOOn_iff_condExp` allows the conditional-expectation
form of the initial-weight hypothesis to be used with these theorems. It states
explicitly that the stopped weight is measurable at the first stopping
time and that the absolute stopped increment is measurable and integrable.
