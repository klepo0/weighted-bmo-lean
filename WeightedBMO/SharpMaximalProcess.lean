import WeightedBMO.PathMaximum

/-!
# The sharp maximal function `X^♯`

`def.dagger` of Khoa Lê, *Maximal inequalities, weighted BMO processes and the largest-jump normaliser*
(arXiv:2211.15550):

  `X^♯_{t,τ} = sup_{s∈[t,τ]} E_s d(X_{s-}, X_τ)`,   `X^♯_τ = X^♯_{0,τ}`,

where `E_· Ξ` denotes a right-continuous version of `t ↦ E_t Ξ`.

This file makes the right-open sharp grid an object of the formalization:
`sharpMaximal` takes the supremum of the conditional-expectation process over
`sup_{q ∈ ℚ ∩ (t,τ]} E_q d(X_{q-}, X_τ)`, read in `ℝ≥0∞`.  The open lower
endpoint is essential: if `t_n ↓ t`, these suprema increase to the one at `t`,
which is the monotone-convergence step behind right-continuity of the mean of
`B_t = E_t Y_{t,τ}` in the paper.  A supremum over `ℚ` is countable, hence:

* `measurable_sharpMaximal`: it is measurable with **no** regularity assumption
  on the paths;
* `sharpMaximal_antitone`: it decreases in `t`, since `(t₂,τ] ⊆ (t₁,τ]` for
  `t₁ ≤ t₂` — this is the monotonicity behind the supermartingale property.

Dellacherie--Meyer II (2.9) then gives an RCLL version of `B`; mathlib does not
currently provide that modification theorem, so `B` remains a hypothesis in the
end-to-end statements.  The current jump omitted by the open lower endpoint is
restored separately by `runningJumpMax`.  With `D_t = sup_{s≤t} d(X_{s-},X_s)`,
`sharpNormalizer B D = B + D` is the normalizer and `sharpWeight B D ε = 2(B+D)+ε`
is the strictly positive RCLL weight used in the paper.  The jump process is not
added to the supermartingale hypothesis: `B+D` need not be a supermartingale.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace WeightedBMO

variable {Ω : Type*} {E : Type*} [PseudoMetricSpace E] [m : MeasurableSpace Ω]
  {μ : Measure Ω} {ℱ : Filtration ℝ m}

/-- The right-open sharp grid
`Y_{t,τ} = sup_{q ∈ ℚ ∩ (t,τ]} E_q d(X_{q-}, X_τ)`, read in `ℝ≥0∞`. -/
noncomputable def sharpMaximal (X Xl : Ω → ℝ → E) (τ t : ℝ) : Ω → ℝ≥0∞ :=
  fun ω => ⨆ q : {q : ℚ // (q : ℝ) ∈ Ioc t τ},
    ENNReal.ofReal (μ[fun ω' => dist (Xl ω' (q : ℝ)) (X ω' τ) | ℱ (q : ℝ)] ω)

/-- The current jump `D_t = d(X_{t-},X_t)`. -/
noncomputable def jumpSize (X Xl : Ω → ℝ → E) (t : ℝ) : Ω → ℝ :=
  fun ω => dist (Xl ω t) (X ω t)

/-- The running jump supremum `D^*_{a,t} = sup_{s∈[a,t]} D_s`. -/
noncomputable def runningJumpMax (X Xl : Ω → ℝ → E) (a t : ℝ) : Ω → ℝ :=
  fun ω => intervalSup (fun s => dist (Xl ω s) (X ω s)) a t

/-- The normalizer `B+D` in the repaired sharp-process construction. -/
noncomputable def sharpNormalizer (B D : Ω → ℝ → ℝ) : Ω → ℝ → ℝ :=
  fun ω t => B ω t + D ω t

/-- The positive BMO weight `2(B+D)+ε` in the repaired construction. -/
noncomputable def sharpWeight (B D : Ω → ℝ → ℝ) (ε : ℝ) : Ω → ℝ → ℝ :=
  fun ω t => 2 * sharpNormalizer B D ω t + ε

/-- The right-open sharp grid evaluated at its initial time. -/
noncomputable def sharpMaximalAt (X Xl : Ω → ℝ → E) (τ : ℝ) : Ω → ℝ≥0∞ :=
  sharpMaximal (μ := μ) (ℱ := ℱ) X Xl τ 0

/-- The right-open sharp grid is measurable because it is a countable supremum
of strongly measurable conditional expectations. -/
theorem measurable_sharpMaximal (X Xl : Ω → ℝ → E) (τ t : ℝ) :
    Measurable (sharpMaximal (μ := μ) (ℱ := ℱ) X Xl τ t) :=
  Measurable.iSup fun q =>
    ENNReal.measurable_ofReal.comp
      ((stronglyMeasurable_condExp (μ := μ) (m := ℱ (q : ℝ))).measurable.mono (ℱ.le _) le_rfl)

theorem measurable_sharpMaximalAt (X Xl : Ω → ℝ → E) (τ : ℝ) :
    Measurable (sharpMaximalAt (μ := μ) (ℱ := ℱ) X Xl τ) :=
  measurable_sharpMaximal X Xl τ 0

theorem sharpMaximal_nonneg (X Xl : Ω → ℝ → E) (τ t : ℝ) (ω : Ω) :
    0 ≤ sharpMaximal (μ := μ) (ℱ := ℱ) X Xl τ t ω := zero_le _

/-- The right-open sharp grid decreases because `(t₂,τ] ⊆ (t₁,τ]` for
`t₁ ≤ t₂`. This is the monotonicity behind the supermartingale property. -/
theorem sharpMaximal_antitone (X Xl : Ω → ℝ → E) (τ : ℝ) :
    Antitone (sharpMaximal (μ := μ) (ℱ := ℱ) X Xl τ) := by
  intro t₁ t₂ ht ω
  refine iSup_le fun q => ?_
  exact le_iSup (fun q : {q : ℚ // (q : ℝ) ∈ Ioc t₁ τ} =>
    ENNReal.ofReal (μ[fun ω' => dist (Xl ω' (q : ℝ)) (X ω' τ) | ℱ (q : ℝ)] ω))
    ⟨q.1, ⟨lt_of_le_of_lt ht q.2.1, q.2.2⟩⟩

/-- Each term of the right-open sharp grid is dominated by its supremum. -/
theorem condExp_le_sharpMaximal (X Xl : Ω → ℝ → E) {τ t : ℝ} (q : ℚ) (hq : (q : ℝ) ∈ Ioc t τ)
    (ω : Ω) :
    ENNReal.ofReal (μ[fun ω' => dist (Xl ω' (q : ℝ)) (X ω' τ) | ℱ (q : ℝ)] ω) ≤
      sharpMaximal (μ := μ) (ℱ := ℱ) X Xl τ t ω :=
  le_iSup (fun q : {q : ℚ // (q : ℝ) ∈ Ioc t τ} =>
    ENNReal.ofReal (μ[fun ω' => dist (Xl ω' (q : ℝ)) (X ω' τ) | ℱ (q : ℝ)] ω))
    ⟨q, hq⟩

end WeightedBMO
