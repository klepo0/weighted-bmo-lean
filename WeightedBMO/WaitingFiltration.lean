import WeightedBMO.RealFirstCrossing

open MeasureTheory Set Filter

namespace WeightedBMO

/-- At time t, the waiting region {t < E} is a single atom. Outside that
region the ambient measurable sets are observable. -/
def waitingObservation {Ω : Type*} (m : MeasurableSpace Ω) (E : Ω → ℝ)
    (t : ℝ) : MeasurableSpace Ω where
  MeasurableSet' A := MeasurableSet[m] A ∧
    ∀ x y, t < E x → t < E y → (x ∈ A ↔ y ∈ A)
  measurableSet_empty := ⟨MeasurableSet.empty, by simp⟩
  measurableSet_compl A hA := ⟨hA.1.compl, fun x y hx hy => not_congr (hA.2 x y hx hy)⟩
  measurableSet_iUnion A hA := ⟨MeasurableSet.iUnion (fun i => (hA i).1),
    fun x y hx hy => by simp only [mem_iUnion]; exact exists_congr fun i => (hA i).2 x y hx hy⟩

/-- The filtration that reveals E once the waiting period ends. -/
def waitingFiltration {Ω : Type*} (m : MeasurableSpace Ω) (E : Ω → ℝ) : Filtration ℝ m where
  seq t := waitingObservation m E t
  mono' _ _ h _ hA := ⟨hA.1, fun x y hx hy => hA.2 x y (h.trans_lt hx) (h.trans_lt hy)⟩
  le' _ _ hA := hA.1

theorem waitingFiltration_rightContinuous {Ω : Type*} (m : MeasurableSpace Ω) (E : Ω → ℝ) :
    RightContinuousFiltration (waitingFiltration m E) := by
  intro t A h
  exact ⟨(h (t + 1) (lt_add_one _)).1, fun x y hx hy => by
    obtain ⟨s, ht, hs⟩ := exists_between (lt_min hx hy)
    exact (h s ht).2 x y (hs.trans_le (min_le_left _ _)) (hs.trans_le (min_le_right _ _))⟩

/-- The deterministic threshold associated to a stopping time in the waiting
filtration. A deterministic horizon guarantees a nonempty set of thresholds. -/
noncomputable def waitingCutoff {Ω : Type*} (E S : Ω → ℝ) : ℝ :=
  sInf {q | 0 ≤ q ∧ ∀ x, q < E x → S x ≤ q}

/-- Before the observation arrives, a stopping rule agrees with a deterministic
cutoff. The assertion is pointwise for the waiting filtration. -/
theorem waitingCutoff_spec {Ω : Type*} {m : MeasurableSpace Ω} {E S : Ω → ℝ}
    (hS : IsStoppingTime (waitingFiltration m E) S) {T : ℝ}
    (hT : 0 ≤ T) (hS0 : ∀ ω, 0 ≤ S ω) (hST : ∀ ω, S ω ≤ T) :
    ∀ ω, min (S ω) (E ω) = min (waitingCutoff E S) (E ω) ∧
      (S ω < E ω ↔ waitingCutoff E S < E ω) := by
  let A := {q | 0 ≤ q ∧ ∀ x, q < E x → S x ≤ q}
  have hA : A.Nonempty := ⟨T, hT, fun x _ => hST x⟩
  have hAb : BddBelow A := ⟨0, fun _ h => h.1⟩
  have hlow ω (hω : S ω < E ω) : waitingCutoff E S ≤ S ω := by
    apply csInf_le hAb
    refine ⟨hS0 ω, fun x hx => ?_⟩
    exact ((hS (S ω)).2 ω x hω hx).mp (Set.mem_setOf_eq.mpr (le_rfl : S ω ≤ S ω))
  have hhigh ω (hω : waitingCutoff E S < E ω) : S ω ≤ waitingCutoff E S := by
    apply le_of_not_gt
    intro hs
    obtain ⟨q, hq, hlt⟩ := exists_lt_of_csInf_lt hA (lt_min hs hω)
    exact (not_lt_of_ge (hq.2 ω (hlt.trans_le (min_le_right _ _))))
      (hlt.trans_le (min_le_left _ _))
  intro ω
  have heq : S ω < E ω ↔ waitingCutoff E S < E ω :=
    ⟨fun h => (hlow ω h).trans_lt h, fun h => (hhigh ω h).trans_lt h⟩
  refine ⟨?_, heq⟩
  by_cases h : S ω < E ω
  · rw [min_eq_left h.le, min_eq_left (heq.mp h).le,
      le_antisymm (hhigh ω (heq.mp h)) (hlow ω h)]
  · rw [min_eq_right (le_of_not_gt h), min_eq_right (le_of_not_gt (mt heq.mpr h))]

/-- A stopped event is constant on the part of the waiting atom that survives
past the cutoff of the stopping rule. -/
theorem waitingCutoff_stopped_atom {Ω : Type*} {m : MeasurableSpace Ω} {E S : Ω → ℝ}
    (hS : IsStoppingTime (waitingFiltration m E) S) {T : ℝ}
    (hT : 0 ≤ T) (hS0 : ∀ ω, 0 ≤ S ω) (hST : ∀ ω, S ω ≤ T)
    {G : Set Ω} (hG : MeasurableSet[hS.measurableSpace] G)
    {x y : Ω} (hx : waitingCutoff E S < E x) (hy : waitingCutoff E S < E y) :
    x ∈ G ↔ y ∈ G := by
  have hxx := (waitingCutoff_spec hS hT hS0 hST x).1
  have hyy := (waitingCutoff_spec hS hT hS0 hST y).1
  rw [min_eq_left hx.le, min_eq_left ((waitingCutoff_spec hS hT hS0 hST x).2.mpr hx).le] at hxx
  rw [min_eq_left hy.le, min_eq_left ((waitingCutoff_spec hS hT hS0 hST y).2.mpr hy).le] at hyy
  have h := (hG (waitingCutoff E S)).2 x y hx hy
  simpa only [mem_inter_iff, mem_setOf_eq, hxx, hyy, le_refl, and_true] using h

end WeightedBMO
