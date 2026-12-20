import Uniruledness.AbelianCover.ToricRealRayNormalizedCharts

/-!
# Compact disk neighborhoods of real toric ray divisors
-/

namespace Uniruledness.AbelianCover

open Set Filter Topology Uniruledness.AppendixA
open scoped Topology LinearAlgebra.Projectivization

noncomputable section

private abbrev R := ↥toricRealPoints
private abbrev D (r : Fin 6) := ↥(toricRealRayDivisor r)
private abbrev N (r : Fin 6) := ↥(toricRealRayNeighborhood r)
private abbrev RayChart (r : Fin 6) := {p : MaximalChart × Fin 3 // chartFacet p.1 p.2 = r}

local instance : T2Space (ℙ ℂ (ToricHomogeneousIndex → ℂ)) := complexProjectivization_t2Space ToricHomogeneousIndex

/-- The closed disk of radius `s` in the actual normal line neighborhood. -/
def ToricRealRayNormData.diskSet {r : Fin 6} (A : ToricRealRayNormData r) (s : ℝ) : Set (N r) :=
  {q | A.squared q ≤ s ^ 2}

theorem ToricRealRayNormData.diskSet_isClosed {r : Fin 6} (A : ToricRealRayNormData r) (s : ℝ) :
    IsClosed (A.diskSet s) := isClosed_le A.squared_continuous continuous_const

private theorem divisorChart_cover (r : Fin 6) (p : D r) :
    ∃ a : RayChart r, p ∈ (toricRealRayDivisorChart r a).source := by
  obtain ⟨i, k, z, hk, _, he⟩ := p.property
  refine ⟨⟨(i, k), hk⟩, ?_⟩
  change p.val ∈ (toricRealVertexChart i).source
  rw [← he]
  exact (toricRealVertexChart i).map_target (by simp)

set_option maxHeartbeats 9000000 in
/-- Every closed fiber disk of finite radius over the compact divisor is
compact in the topology of the actual toric ray neighborhood. -/
theorem ToricRealRayNormData.diskSet_isCompact {r : Fin 6} (A : ToricRealRayNormData r)
    (s : ℝ) (hs : 0 ≤ s) : IsCompact (A.diskSet s) := by
  classical
  letI := toricRealRayDivisor_compactSpace r
  let a (p : D r) := (divisorChart_cover r p).choose
  have ha (p : D r) : p ∈ (toricRealRayDivisorChart r (a p)).source :=
    (divisorChart_cover r p).choose_spec
  have hLocal (p : D r) :
      ∃ K : Set (D r), IsCompact K ∧ p ∈ interior K ∧ K ⊆ (toricRealRayDivisorChart r (a p)).source :=
    exists_compact_subset (toricRealRayDivisorChart r (a p)).open_source (ha p)
  let K (p : D r) := (hLocal p).choose
  have hK (p : D r) := (hLocal p).choose_spec
  have hCover : (univ : Set (D r)) ⊆ ⋃ p, interior (K p) :=
    fun p _ => mem_iUnion.mpr ⟨p, (hK p).2.1⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p : D r => interior (K p)) (fun _ => isOpen_interior) hCover
  let G (p : D r) := (A.normalizedChart (a p)).symm '' (K p ×ˢ Icc (-s) s)
  have hTarget (p : D r) : K p ×ˢ Icc (-s) s ⊆ (A.normalizedChart (a p)).target := by
    intro v hv
    rw [A.normalizedChart_target]
    exact (hK p).2.2 hv.1
  have hG (p : D r) : IsCompact (G p) :=
    ((hK p).1.prod isCompact_Icc).image_of_continuousOn
      ((A.normalizedChart (a p)).symm.continuousOn.mono (hTarget p))
  have hUnion (u : Finset (D r)) : IsCompact (⋃ p ∈ u, G p) := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert p u hp hi =>
        rw [Finset.set_biUnion_insert]
        exact (hG p).union hi
  have hSubset : A.diskSet s ⊆ ⋃ p ∈ t, G p := by
    intro q hq
    let p := toricRealRayProjection r q
    obtain ⟨v, hv⟩ := mem_iUnion.mp (ht (mem_univ p))
    obtain ⟨hvt, hvK⟩ := mem_iUnion.mp hv
    let c := A.normalizedChart (a v)
    have hpK : p ∈ K v := interior_subset hvK
    have hpS : p ∈ (toricRealRayDivisorChart r (a v)).source := (hK v).2.2 hpK
    have hSrc : q ∈ c.source := by
      rw [A.normalizedChart_source]
      exact (toricRealRayProjection_mem_chart_iff r (a v).val.1 (a v).val.2 (a v).property q).mp hpS
    have hProj : (c q).1 = p := rfl
    have hV : (c q).2 ^ 2 ≤ s ^ 2 := (A.normalizedChart_squared (a v) q hSrc) ▸ hq
    have hB : (c q).2 ∈ Icc (-s) s := by
      have hAbs : |(c q).2| ≤ |s| := sq_le_sq.mp hV
      rw [abs_of_nonneg hs] at hAbs
      exact abs_le.mp hAbs
    exact mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨hvt, ⟨c q, ⟨hProj.symm ▸ hpK, hB⟩, c.left_inv hSrc⟩⟩⟩
  exact (hUnion t).of_isClosed_subset (A.diskSet_isClosed s) hSubset

/-- The disk neighborhood as an actual subset of the ambient compact real toric base. -/
def ToricRealRayNormData.ambientDisk {r : Fin 6} (A : ToricRealRayNormData r) (s : ℝ) : Set R :=
  Subtype.val '' A.diskSet s

theorem ToricRealRayNormData.ambientDisk_isCompact {r : Fin 6} (A : ToricRealRayNormData r)
    (s : ℝ) (hs : 0 ≤ s) : IsCompact (A.ambientDisk s) :=
  (A.diskSet_isCompact s hs).image continuous_subtype_val

theorem ToricRealRayNormData.ambientDisk_isClosed {r : Fin 6} (A : ToricRealRayNormData r)
    (s : ℝ) (hs : 0 ≤ s) : IsClosed (A.ambientDisk s) :=
  (A.ambientDisk_isCompact s hs).isClosed

theorem ToricRealRayNormData.ambientDisk_zero {r : Fin 6} (A : ToricRealRayNormData r) :
    A.ambientDisk 0 = toricRealRayDivisor r := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hz : A.squared q = 0 := le_antisymm
      (by simpa [ToricRealRayNormData.diskSet] using hq) (A.squared_nonneg q)
    exact (A.squared_eq_zero_iff q).mp hz
  · intro hp
    let q : N r := ⟨p, toricRealRayDivisor_subset_neighborhood r hp⟩
    exact ⟨q, by
      change A.squared q ≤ (0 : ℝ) ^ 2
      rw [(A.squared_eq_zero_iff q).mpr hp]
      norm_num, rfl⟩

/-- Every sufficiently small disk neighborhood of the divisor fits
inside any prescribed open neighborhood of that actual divisor. -/
theorem ToricRealRayNormData.exists_ambientDisk_subset {r : Fin 6} (A : ToricRealRayNormData r)
    (O : Set R) (hO : IsOpen O) (hSub : toricRealRayDivisor r ⊆ O) :
    ∃ s : ℝ, 0 < s ∧ A.ambientDisk s ⊆ O := by
  let K := A.diskSet 1 ∩ Subtype.val ⁻¹' Oᶜ
  have hK : IsCompact K := (A.diskSet_isCompact 1 zero_le_one).inter_right
    (hO.isClosed_compl.preimage continuous_subtype_val)
  by_cases hEmpty : K.Nonempty
  · obtain ⟨p, hp, hMin⟩ := hK.exists_isMinOn hEmpty A.squared_continuous.continuousOn
    have hOutside : p.val ∉ O := hp.2
    have hPos : 0 < A.squared p := lt_of_le_of_ne (A.squared_nonneg p)
      (fun he => hOutside (hSub ((A.squared_eq_zero_iff p).mp he.symm)))
    let s := min (1 / 2 : ℝ) (Real.sqrt (A.squared p) / 2)
    have hs : 0 < s := lt_min (by norm_num) (by positivity)
    have hs₁ : s ≤ 1 / 2 := min_le_left _ _
    have hs₂ : s ≤ Real.sqrt (A.squared p) / 2 := min_le_right _ _
    have hSq : s ^ 2 < A.squared p := by
      have hSqrt := Real.sq_sqrt hPos.le
      nlinarith [Real.sqrt_nonneg (A.squared p), mul_nonneg hs.le (Real.sqrt_nonneg (A.squared p)), mul_nonneg hs.le (show 0 ≤ Real.sqrt (A.squared p) / 2 - s by linarith)]
    refine ⟨s, hs, ?_⟩
    rintro q ⟨x, hx, rfl⟩
    by_contra hNot
    have hx₁ : x ∈ A.diskSet 1 := by
      change A.squared x ≤ (1 : ℝ) ^ 2
      have hx' : A.squared x ≤ s ^ 2 := hx
      nlinarith [hs.le, hs₁, mul_nonneg hs.le (show 0 ≤ (1 : ℝ) - s by linarith)]
    have hxK : x ∈ K := ⟨hx₁, hNot⟩
    exact (not_lt_of_ge (hMin hxK)) (lt_of_le_of_lt hx hSq)
  · refine ⟨1, zero_lt_one, ?_⟩
    rintro q ⟨x, hx, rfl⟩
    by_contra hNot
    exact hEmpty ⟨x, hx, hNot⟩

end

end Uniruledness.AbelianCover
