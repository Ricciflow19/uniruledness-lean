import Uniruledness.AbelianCover.NormalizationWallSphereDiskCharts

/-! A map on the two closed discs of the compactified complex plane
descends to a continuous sphere map when the equator values agree. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped OnePoint

noncomputable section

private abbrev D := closedBall (0 : ℂ) 1
private abbrev S := sphere (0 : ℂ) 1

private def twoDiskSphereMap : C(D ⊕ D, OnePoint ℂ) :=
  ⟨Sum.elim (wallSphereDiskChart 0) (wallSphereDiskChart 1),
    continuous_sum_dom.mpr ⟨(wallSphereDiskChart 0).continuous, (wallSphereDiskChart 1).continuous⟩⟩

private theorem left_diskChart_apply (x : D) : wallSphereDiskChart 0 x = (x.val : OnePoint ℂ) := rfl

private theorem right_diskChart_apply (x : D) :
    wallSphereDiskChart 1 x = if x.val = 0 then ∞ else (x.val⁻¹ : ℂ) := rfl

private theorem right_diskChart_injective : Injective (wallSphereDiskChart 1) := by
  intro x y h
  rw [right_diskChart_apply, right_diskChart_apply] at h
  by_cases hx : x.val = 0 <;> by_cases hy : y.val = 0
  · exact Subtype.ext (hx.trans hy.symm)
  · rw [ite_eq_left hx, ite_eq_right hy] at h
    exact (OnePoint.coe_ne_infty _ h.symm).elim
  · rw [ite_eq_right hx, ite_eq_left hy] at h
    exact (OnePoint.coe_ne_infty _ h).elim
  · rw [ite_eq_right hx, ite_eq_right hy] at h
    exact Subtype.ext (inv_injective (OnePoint.coe_injective h))

private theorem same_diskChart_equator {x y : D}
    (h : wallSphereDiskChart 0 x = wallSphereDiskChart 1 y) :
    ∃ z : S, x = exceptionalWallLeftBoundary z ∧ y = exceptionalWallRightBoundary z := by
  rw [left_diskChart_apply, right_diskChart_apply] at h
  by_cases hy : y.val = 0
  · rw [ite_eq_left hy] at h
    exact (OnePoint.coe_ne_infty _ h).elim
  rw [ite_eq_right hy] at h
  have he : x.val = y.val⁻¹ := OnePoint.coe_injective h
  have hProd : ‖x.val‖ * ‖y.val‖ = 1 := by
    rw [he, norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have hNormX := mem_closedBall_zero_iff.mp x.property
  have hNormY := mem_closedBall_zero_iff.mp y.property
  have hX : ‖x.val‖ = 1 := le_antisymm hNormX (by
    calc
      1 = ‖x.val‖ * ‖y.val‖ := hProd.symm
      _ ≤ ‖x.val‖ * 1 := mul_le_mul_of_nonneg_left hNormY (norm_nonneg _)
      _ = ‖x.val‖ := mul_one _)
  let z : S := ⟨x.val, mem_sphere_zero_iff_norm.mpr hX⟩
  refine ⟨z, Subtype.ext rfl, Subtype.ext ?_⟩
  change y.val = x.val⁻¹
  rw [he, inv_inv]

private theorem twoDiskSphereMap_surjective : Surjective twoDiskSphereMap := by
  intro z
  induction z using OnePoint.rec with
  | infty =>
    refine ⟨Sum.inr ⟨0, mem_closedBall_self zero_le_one⟩, ?_⟩
    change wallSphereDiskChart 1 ⟨0, mem_closedBall_self zero_le_one⟩ = ∞
    rw [right_diskChart_apply, ite_eq_left rfl]
  | coe z =>
    by_cases hz : ‖z‖ ≤ 1
    · exact ⟨Sum.inl ⟨z, mem_closedBall_zero_iff.mpr hz⟩, rfl⟩
    have hz₀ : z ≠ 0 := fun h => hz (by simp [h])
    have hz' : ‖z⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge hz))
    refine ⟨Sum.inr ⟨z⁻¹, mem_closedBall_zero_iff.mpr hz'⟩, ?_⟩
    change wallSphereDiskChart 1 ⟨z⁻¹, mem_closedBall_zero_iff.mpr hz'⟩ = _
    rw [right_diskChart_apply, ite_eq_right (inv_ne_zero hz₀), inv_inv]

/-- Every point lies in one of the two closed affine discs. -/
theorem wallSphereDiskChart_cover (z : OnePoint ℂ) :
    z ∈ range (wallSphereDiskChart 0) ∪ range (wallSphereDiskChart 1) := by
  obtain ⟨x, rfl⟩ := twoDiskSphereMap_surjective z
  rcases x with x | x
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨x, rfl⟩

private theorem twoDiskSphereMap_isQuotientMap : IsQuotientMap twoDiskSphereMap :=
  twoDiskSphereMap.continuous.isClosedMap.isQuotientMap twoDiskSphereMap.continuous
    twoDiskSphereMap_surjective

/-- Glue any two continuous closed-disc maps along the inversion
identification of their unit equators to obtain a continuous sphere. -/
theorem exists_twoDiskSphere_map {M : Type*} [TopologicalSpace M]
    (F G : C(D, M))
    (h : ∀ z : S, F (exceptionalWallLeftBoundary z) = G (exceptionalWallRightBoundary z)) :
    ∃ f : C(OnePoint ℂ, M), (∀ z : D, f (wallSphereDiskChart 0 z) = F z) ∧
      ∀ z : D, f (wallSphereDiskChart 1 z) = G z := by
  let map : C(D ⊕ D, M) := ⟨Sum.elim F G, continuous_sum_dom.mpr ⟨F.continuous, G.continuous⟩⟩
  have hFactors : FactorsThrough map twoDiskSphereMap := by
    intro x y he
    rcases x with x | x <;> rcases y with y | y
    · have hxy : x = y := Subtype.ext (OnePoint.coe_injective he)
      exact congrArg F hxy
    · obtain ⟨z, hx, hy⟩ := same_diskChart_equator he
      exact (congrArg F hx).trans ((h z).trans (congrArg G hy).symm)
    · obtain ⟨z, hy, hx⟩ := same_diskChart_equator he.symm
      exact (congrArg G hx).trans ((h z).symm.trans (congrArg F hy).symm)
    · exact congrArg G (right_diskChart_injective he)
  let f := twoDiskSphereMap_isQuotientMap.lift map hFactors
  have hf := twoDiskSphereMap_isQuotientMap.lift_comp map hFactors
  exact ⟨f, fun z => ContinuousMap.congr_fun hf (Sum.inl z),
    fun z => ContinuousMap.congr_fun hf (Sum.inr z)⟩

set_option maxHeartbeats 6500000 in
/-- A continuous family of two pairs of disk maps descends
simultaneously through their equator identifications. -/
theorem exists_twoDiskSphere_map_family {T M : Type*} [TopologicalSpace T] [CompactSpace T]
    [T2Space T] [TopologicalSpace M] (F G : C(T × D, M))
    (h : ∀ t (z : S), F (t, exceptionalWallLeftBoundary z) = G (t, exceptionalWallRightBoundary z)) :
    ∃ f : C(T × OnePoint ℂ, M),
      (∀ t z, f (t, wallSphereDiskChart 0 z) = F (t, z)) ∧
      ∀ t z, f (t, wallSphereDiskChart 1 z) = G (t, z) := by
  let P : C((T × D) ⊕ (T × D), T × OnePoint ℂ) :=
    ⟨Sum.elim (fun z => (z.1, wallSphereDiskChart 0 z.2))
      (fun z => (z.1, wallSphereDiskChart 1 z.2)),
      continuous_sum_dom.mpr ⟨continuous_fst.prodMk ((wallSphereDiskChart 0).continuous.comp continuous_snd),
        continuous_fst.prodMk ((wallSphereDiskChart 1).continuous.comp continuous_snd)⟩⟩
  have hSurj : Surjective P := by
    rintro ⟨t, z⟩
    rcases wallSphereDiskChart_cover z with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨Sum.inl (t, x), rfl⟩
    · exact ⟨Sum.inr (t, x), rfl⟩
  have hQuot : IsQuotientMap P :=
    P.continuous.isClosedMap.isQuotientMap P.continuous hSurj
  let map : C((T × D) ⊕ (T × D), M) :=
    ⟨Sum.elim F G, continuous_sum_dom.mpr ⟨F.continuous, G.continuous⟩⟩
  have hFactors : FactorsThrough map P := by
    intro x y he
    rcases x with ⟨t, x⟩ | ⟨t, x⟩ <;> rcases y with ⟨s, y⟩ | ⟨s, y⟩
    · have ht : t = s := congrArg Prod.fst he
      subst s
      have hx : x = y := Subtype.ext (OnePoint.coe_injective (congrArg Prod.snd he))
      exact congrArg (fun z => F (t, z)) hx
    · have ht : t = s := congrArg Prod.fst he
      subst s
      obtain ⟨z, hx, hy⟩ := same_diskChart_equator (congrArg Prod.snd he)
      exact (congrArg (fun w => F (t, w)) hx).trans ((h t z).trans
        (congrArg (fun w => G (t, w)) hy).symm)
    · have ht : t = s := congrArg Prod.fst he
      subst s
      obtain ⟨z, hy, hx⟩ := same_diskChart_equator (congrArg Prod.snd he).symm
      exact (congrArg (fun w => G (t, w)) hx).trans ((h t z).symm.trans
        (congrArg (fun w => F (t, w)) hy).symm)
    · have ht : t = s := congrArg Prod.fst he
      subst s
      exact congrArg (fun z => G (t, z)) (right_diskChart_injective (congrArg Prod.snd he))
  let f := hQuot.lift map hFactors
  have hf := hQuot.lift_comp map hFactors
  exact ⟨f, fun t z => ContinuousMap.congr_fun hf (Sum.inl (t, z)),
    fun t z => ContinuousMap.congr_fun hf (Sum.inr (t, z))⟩

end

end Uniruledness.AbelianCover
