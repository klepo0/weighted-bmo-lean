import WeightedBMO.SharpTail
import WeightedBMO.SupermartingaleWeakType

/-!
# The tail bound of `thm.sharp`(ii)

This file completes part (ii) of Theorem 1.7 (`thm.sharp`) of Khoa Lê, *Maximal
inequalities, weighted BMO processes and the largest-jump normaliser*
(arXiv:2211.15550): on every `ℱ 0`-measurable event `G`,

  `μ (G ∩ {∃ k ≤ n, u (1 + J_k) < S_k}) ≤ exp (-I_u (min c a_u)) · μ G`,

for unit budget, costs `ζ k ∈ [0, c]` with `c > 0` and the shifted measurability
`StronglyMeasurable[ℱ (k+1)] (ζ k)` used by the supermartingale `W^λ` of
`WeightedBMO/SharpTail.lean`.

The route is the one of the paper: the crossing event is contained in the event that the
supermartingale `W^λ` exceeds `exp (I_u c')` before time `n`, and the event-tested
maximal inequality `supermartingale_max_le_of_measurableSet_zero` of
`WeightedBMO/SupermartingaleWeakType.lean` converts that into a bound by the mass of `G`.
The exponent comparison at the crossing step uses `Fu_lambdaU_ge` when `c ≤ a_u` and
`Fu_lambdaU_au_ge` otherwise, so no bound on `J_k` is needed in the second case.

`λ` is a reserved token in Lean 4, so the paper's `λ` is `lam` here.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace WeightedBMO

section Plumbing

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m}

omit [IsProbabilityMeasure μ] in
theorem ae_sum_range_le {b : ℕ → Ω → ℝ} {n : ℕ}
    (hbud : ∀ᵐ ω ∂μ, ∑ j ∈ Finset.range (n + 1), b j ω ≤ 1)
    (hnn : ∀ᵐ ω ∂μ, ∀ j ≤ n, 0 ≤ b j ω) :
    ∀ᵐ ω ∂μ, ∀ k ≤ n, ∑ j ∈ Finset.range k, b j ω ≤ 1 := by
  filter_upwards [hbud, hnn] with ω hbudω hnnω k hk
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) hbudω
  · intro j hj
    simp only [Finset.mem_range] at hj ⊢
    omega
  · intro j hj _
    exact hnnω j (by simp only [Finset.mem_range] at hj; omega)

omit [IsProbabilityMeasure μ] in
theorem ae_forall_le {ζ : ℕ → Ω → ℝ} {c : ℝ} {n : ℕ}
    (hcost : ∀ k, ζ k ≤ᵐ[μ] fun _ => c) :
    ∀ᵐ ω ∂μ, ∀ k ≤ n, ζ k ω ≤ c := by
  have h := MeasureTheory.ae_all_iff.2 (fun k => hcost k)
  filter_upwards [h] with ω hω k _
  exact hω k

theorem ennreal_le_mul_exp_neg {ρ : ℝ} {A B : ℝ≥0∞}
    (h : ENNReal.ofReal (Real.exp ρ) * A ≤ B) :
    A ≤ ENNReal.ofReal (Real.exp (-ρ)) * B := by
  have hpos : (0:ℝ) < Real.exp ρ := Real.exp_pos ρ
  have hne0 : ENNReal.ofReal (Real.exp ρ) ≠ 0 := (ENNReal.ofReal_pos.2 hpos).ne'
  have hnetop : ENNReal.ofReal (Real.exp ρ) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc A = (ENNReal.ofReal (Real.exp ρ))⁻¹ * (ENNReal.ofReal (Real.exp ρ) * A) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
    _ ≤ (ENNReal.ofReal (Real.exp ρ))⁻¹ * B := mul_le_mul_left' h _
    _ = ENNReal.ofReal (Real.exp (-ρ)) * B := by
        have hinv : ENNReal.ofReal (Real.exp (-ρ)) = (ENNReal.ofReal (Real.exp ρ))⁻¹ := by
          rw [Real.exp_neg]
          exact ENNReal.ofReal_inv_of_pos hpos
        rw [hinv]


/-- The event that the normalised largest-jump ratio crosses the level `u`. -/
def Crosses (ζ : ℕ → Ω → ℝ) (u : ℝ) (n : ℕ) : Set Ω :=
  {ω | ∃ k ≤ n, u * (1 + Jmax ζ k ω) < Scost ζ k ω}

private theorem sharp_upper_of_saddle {ζ : ℕ → Ω → ℝ} {u lam ρ : ℝ} {n : ℕ}
    (hu : 1 < u) (hlamp : 0 < lam) (hζ0 : ∀ k ω, 0 ≤ ζ k ω)
    (hζm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ζ k))
    (hζi : ∀ k, Integrable (ζ k) μ)
    (hbudget : ∀ᵐ ω ∂μ, ∑ j ∈ Finset.range (n + 1), bcond μ ℱ ζ j ω ≤ 1)
    (hWint : ∀ k, Integrable (Wlam ζ (bcond μ ℱ ζ) lam k) μ)
    (hrate : ∀ᵐ ω ∂μ, ∀ k ≤ n, 0 < Jmax ζ k ω → ρ ≤ Fu u lam (Jmax ζ k ω))
    {G : Set Ω} (hG : MeasurableSet[ℱ 0] G) :
    μ (G ∩ Crosses ζ u n) ≤ ENNReal.ofReal (Real.exp (-ρ)) * μ G := by
  set W := Wlam ζ (bcond μ ℱ ζ) lam with hWdef
  have hsm : Supermartingale W ℱ μ := by
    rw [hWdef]
    exact Wlam_supermartingale hlamp.le hζ0 hζm hζi hWint
  have hW0 : ∀ k ω, 0 ≤ W k ω := fun k ω => by
    rw [hWdef]
    exact (Wlam_pos hζ0 hlamp.le k ω).le
  -- the a.e. pointwise facts
  have hbnn : ∀ᵐ ω ∂μ, ∀ j ≤ n, 0 ≤ bcond μ ℱ ζ j ω := by
    have h := MeasureTheory.ae_all_iff.2 (fun j => bcond_nonneg (μ := μ) (ℱ := ℱ) (ζ := ζ) hζ0 j)
    filter_upwards [h] with ω hω j _
    exact hω j
  have hbud' : ∀ᵐ ω ∂μ, ∀ k ≤ n, ∑ j ∈ Finset.range k, bcond μ ℱ ζ j ω ≤ 1 :=
    ae_sum_range_le hbudget hbnn
  have hkey : ∀ᵐ ω ∂μ, ω ∈ G ∩ Crosses ζ u n → Real.exp ρ ≤ subMax W n ω := by
    filter_upwards [hbud', hrate] with ω hbudω hrateω hmem
    obtain ⟨k, hkn, hcross⟩ := hmem.2
    have hJpos : 0 < Jmax ζ k ω := by
      rcases eq_or_lt_of_le (Jmax_nonneg k ω) with h | h
      · exfalso
        have hS0 : Scost ζ k ω = 0 := Scost_eq_zero_of_Jmax_eq_zero hζ0 h.symm
        rw [← h, hS0] at hcross
        nlinarith
      · exact h
    have hF := hrateω k hkn hJpos
    have hlog : Fu u lam (Jmax ζ k ω) < Real.log (W k ω) := by
      rw [hWdef]
      exact log_Wlam_gt_Fu hu hlamp hζ0 (hbudω k hkn) hcross
    have hWpos : 0 < W k ω := by rw [hWdef]; exact Wlam_pos hζ0 hlamp.le k ω
    have hWgt : Real.exp ρ < W k ω := by
      have h1 : Real.exp ρ < Real.exp (Real.log (W k ω)) :=
        Real.exp_lt_exp.mpr (lt_of_le_of_lt hF hlog)
      rwa [Real.exp_log hWpos] at h1
    have hle : W k ω ≤ subMax W n ω :=
      Finset.le_sup' (f := fun k => W k ω) (Finset.mem_range.2 (by omega))
    exact le_of_lt (lt_of_lt_of_le hWgt hle)
  have hmono : μ (G ∩ Crosses ζ u n) ≤ μ ({ω | Real.exp ρ ≤ subMax W n ω} ∩ G) := by
    refine measure_mono_ae ?_
    filter_upwards [hkey] with ω hω hmem
    exact ⟨hω hmem, hmem.1⟩
  have hmax := supermartingale_max_le_of_measurableSet_zero (μ := μ) hsm hW0
    (α := Real.exp ρ) (Real.exp_pos ρ) n hG
  have hW0val : ∀ ω, W 0 ω = 1 := fun ω => by
    rw [hWdef]
    simp [Wlam]
  have hint : ∫ ω in G, W 0 ω ∂μ = μ.real G := by
    simp only [hW0val]
    simp
  have hofreal : ENNReal.ofReal (∫ ω in G, W 0 ω ∂μ) = μ G := by
    rw [hint, MeasureTheory.ofReal_measureReal]
  rw [hofreal] at hmax
  exact le_trans hmono (ennreal_le_mul_exp_neg hmax)

/-- Finite-cap sharp tail, event-tested form: on every `ℱ 0`-measurable event `G`, the
probability that the normalised largest-jump ratio exceeds `u` is at most
`exp (-I_u (min c a_u))` times the mass of `G`. -/
theorem thm_sharp_upper {ζ : ℕ → Ω → ℝ} {u c : ℝ} {n : ℕ} (hu : 1 < u) (hc : 0 < c)
    (hζ0 : ∀ k ω, 0 ≤ ζ k ω)
    (hζm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ζ k))
    (hζi : ∀ k, Integrable (ζ k) μ)
    (hcost : ∀ k, ζ k ≤ᵐ[μ] fun _ => c)
    (hbudget : ∀ᵐ ω ∂μ, ∑ j ∈ Finset.range (n + 1), bcond μ ℱ ζ j ω ≤ 1)
    (hWint : ∀ k, Integrable (Wlam ζ (bcond μ ℱ ζ) (lambdaU u (min c (au u))) k) μ)
    {G : Set Ω} (hG : MeasurableSet[ℱ 0] G) :
    μ (G ∩ Crosses ζ u n) ≤
      ENNReal.ofReal (Real.exp (-(Iu u (min c (au u))))) * μ G := by
  apply sharp_upper_of_saddle hu (lambdaU_pos hu (lt_min hc (au_pos hu)))
    hζ0 hζm hζi hbudget hWint _ hG
  filter_upwards [ae_forall_le (n := n) hcost] with ω hcostω k hkn hJpos
  rcases le_or_lt c (au u) with hcau | hcau
  · rw [min_eq_left hcau]
    exact Fu_lambdaU_ge hu hJpos
      (Jmax_le_of_le (fun j hj => hcostω j (by omega)) hc.le) hcau
  · rw [min_eq_right hcau.le]
    exact Fu_lambdaU_au_ge hu hJpos

/-- The unrestricted event-tested sharp tail in the unit-budget formulation. -/
theorem thm_sharp_upper_unbounded {ζ : ℕ → Ω → ℝ} {u : ℝ} {n : ℕ} (hu : 1 < u)
    (hζ0 : ∀ k ω, 0 ≤ ζ k ω)
    (hζm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ζ k))
    (hζi : ∀ k, Integrable (ζ k) μ)
    (hbudget : ∀ᵐ ω ∂μ, ∑ j ∈ Finset.range (n + 1), bcond μ ℱ ζ j ω ≤ 1)
    (hWint : ∀ k, Integrable (Wlam ζ (bcond μ ℱ ζ) (lambdaU u (au u)) k) μ)
    {G : Set Ω} (hG : MeasurableSet[ℱ 0] G) :
    μ (G ∩ Crosses ζ u n) ≤ ENNReal.ofReal (Real.exp (-(u * xu u))) * μ G := by
  rw [← Iu_au hu]
  exact sharp_upper_of_saddle hu (lambdaU_pos hu (au_pos hu)) hζ0 hζm hζi hbudget hWint
    (ae_of_all μ fun ω k _ hJpos => Fu_lambdaU_au_ge hu hJpos) hG

end Plumbing

end WeightedBMO
