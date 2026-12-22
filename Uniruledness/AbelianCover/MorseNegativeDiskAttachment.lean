import Uniruledness.AbelianCover.MorseLoweredSublevelRetraction

/-! The negative disk produced at a Morse critical point is
embedded and meets the old sublevel exactly in its boundary. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology

noncomputable section

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {M : Type} [TopologicalSpace M] [T2Space M]

/-- The negative disk has its natural coordinate parametrization,
and the lower sublevel meets it precisely along the sphere at
the lower regular height. -/
theorem exists_morseChartNegativeDisk_attachment
    (f : M → ℝ) (c : OpenPartialHomeomorph M (E × V)) (h : ℝ)
    (hQ : ∀ x ∈ c.source, f x = h + quadraticMorseFunction (c x))
    {a : ℝ} (ha : 0 ≤ a)
    (hTarget : {z : E × V | ‖z.1‖ ^ 2 ≤ a ∧ z.2 = 0} ⊆ c.target) :
    ∃ e : C(closedBall (0 : E) (Real.sqrt a), M), IsClosedEmbedding e ∧
      range e = morseChartNegativeDisk c a ∧
      (∀ x, e x = c.symm (x.val, 0)) ∧
      ∀ x, f (e x) ≤ h - a ↔ x.val ∈ sphere (0 : E) (Real.sqrt a) := by
  let D := closedBall (0 : E) (Real.sqrt a)
  let k (x : D) : E × V := (x.val, 0)
  have hk (x : D) : k x ∈ c.target := by
    apply hTarget
    exact ⟨(Real.le_sqrt (norm_nonneg _) ha).mp (mem_closedBall_zero_iff.mp x.property), rfl⟩
  let e : C(D, M) := ⟨c.symm ∘ k, c.continuousOn_symm.comp_continuous
    (continuous_subtype_val.prodMk continuous_const) hk⟩
  have hInj : Injective e := fun x y he =>
    Subtype.ext (congrArg Prod.fst (c.symm.injOn (hk x) (hk y) he))
  let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  refine ⟨e, e.continuous.isClosedEmbedding hInj, ?_, fun _ => rfl, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨k x, ⟨(Real.le_sqrt (norm_nonneg _) ha).mp (mem_closedBall_zero_iff.mp x.property), rfl⟩, rfl⟩
    · rintro ⟨z, hz, he⟩
      have hz' : ‖z.1‖ ≤ Real.sqrt a := (Real.le_sqrt (norm_nonneg _) ha).mpr hz.1
      refine ⟨⟨z.1, mem_closedBall_zero_iff.mpr hz'⟩, ?_⟩
      change c.symm (z.1, 0) = y
      rw [← hz.2, Prod.mk.eta, he]
  · intro x
    change f (c.symm (k x)) ≤ h - a ↔ _
    rw [hQ _ (c.map_target (hk x)), c.right_inv (hk x), mem_sphere_zero_iff_norm]
    simp only [k, quadraticMorseFunction, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_sub]
    have hx := mem_closedBall_zero_iff.mp x.property
    have hSq := Real.sq_sqrt ha
    have hNonneg := Real.sqrt_nonneg a
    constructor
    · intro hle
      nlinarith [norm_nonneg x.val]
    · intro he
      rw [he, hSq]
      exact le_rfl

end

end Uniruledness.AbelianCover
