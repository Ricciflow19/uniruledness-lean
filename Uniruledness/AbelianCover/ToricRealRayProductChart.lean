import Uniruledness.AbelianCover.ToricRealRayRetraction
import Uniruledness.AbelianCover.RealIncidenceBaseChartTransitions

/-!
# Line-bundle product charts of the actual toric ray neighborhoods
-/

namespace Uniruledness.AbelianCover

open Set Filter Topology Uniruledness.AppendixA
open scoped ContDiff Topology

noncomputable section

private abbrev U := Fin 3 → ℝ
private abbrev R := ↥toricRealPoints
private abbrev N (r : Fin 6) := ↥(toricRealRayNeighborhood r)
private abbrev D (r : Fin 6) := ↥(toricRealRayDivisor r)

private theorem vertexMap_injective (i : MaximalChart) : Function.Injective (toricRealVertexMap i) :=
  fun _ _ h => (toricRealVertexChart i).symm.injOn (by simp) (by simp) h

private theorem vertexMap_continuous (i : MaximalChart) : Continuous (toricRealVertexMap i) :=
  ((toricComplexVertexMap_openEmbedding i).continuous.comp realToricCoordinateInclusion.continuous).subtype_mk _

private def replaceNormal (k : Fin 3) (z : U) (a : ℝ) : U := fun j => if j = k then a else z j

private theorem replaceNormal_continuous (k : Fin 3) : Continuous (fun x : U × ℝ => replaceNormal k x.1 x.2) := by
  apply continuous_pi
  intro j
  by_cases hj : j = k
  · simpa [replaceNormal, hj] using (continuous_snd : Continuous (Prod.snd : U × ℝ → ℝ))
  · simp only [replaceNormal, hj, ite_false]
    exact (continuous_apply j).comp (continuous_fst : Continuous (Prod.fst : U × ℝ → U))

/-- In any shared-ray chart the actual projection sets just the
normal coordinate to zero. -/
theorem toricRealRayProjection_chart (r : Fin 6) (i : MaximalChart) (k : Fin 3) (hk : chartFacet i k = r)
    (q : N r) (hq : q.val ∈ (toricRealVertexChart i).source) :
    (toricRealRayProjection r q).val =
      toricRealVertexMap i (realRayScaleCoordinates k 0 (toricRealVertexChart i q.val)) := by
  let z := toricRealVertexChart i q.val
  have h : q = ⟨toricRealVertexMap i z, ⟨i, k, z, hk, rfl⟩⟩ :=
    Subtype.ext ((toricRealVertexChart i).left_inv hq).symm
  change (toricRealRayScale r 0 q).val = _
  exact (congrArg (fun q => (toricRealRayScale r 0 q).val) h).trans
    (toricRealRayScale_vertex r 0 i k z hk)

private theorem divisorCoordinate_zero (r : Fin 6) (i : MaximalChart) (k : Fin 3)
    (hk : chartFacet i k = r) (p : D r) (hp : p.val ∈ (toricRealVertexChart i).source) :
    toricRealVertexChart i p.val k = 0 := by
  let z := toricRealVertexChart i p.val
  have hZ : toricRealVertexMap i z = p.val := (toricRealVertexChart i).left_inv hp
  obtain ⟨l, hl, h0⟩ := (toricRealRayDivisor_vertex_iff r i z).mp (hZ.symm ▸ p.property)
  have he : l = k := chartFacet_injective i (hl.trans hk.symm)
  exact he ▸ h0

/-- The actual shared-ray neighborhood has a product chart over the corresponding
open subset of the real divisor, with the normal coordinate as product fiber. -/
def toricRealRayProductChart (r : Fin 6) (i : MaximalChart) (k : Fin 3) (hk : chartFacet i k = r) :
    OpenPartialHomeomorph (N r) (D r × ℝ) := by
  let c := toricRealVertexChart i
  let S : Set (N r) := Subtype.val ⁻¹' c.source
  let T : Set (D r × ℝ) := (fun p : D r × ℝ => p.1.val) ⁻¹' c.source
  let f (q : N r) : D r × ℝ := (toricRealRayProjection r q, c q.val k)
  let g (p : D r × ℝ) : N r :=
    ⟨toricRealVertexMap i (replaceNormal k (c p.1.val) p.2), ⟨i, k, _, hk, rfl⟩⟩
  have hC₁ : ContinuousOn (fun q : N r => c q.val) S :=
    c.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hq => hq)
  have hC₂ : ContinuousOn (fun p : D r × ℝ => c p.1.val) T :=
    c.continuousOn.comp (continuous_subtype_val.comp continuous_fst).continuousOn (fun _ hp => hp)
  refine
    { toFun := f
      invFun := g
      source := S
      target := T
      map_source' := ?_
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      open_source := c.open_source.preimage continuous_subtype_val
      open_target := c.open_source.preimage (continuous_subtype_val.comp continuous_fst)
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }
  · intro q hq
    exact (toricRealRayProjection_mem_chart_iff r i k hk q).mpr hq
  · intro p _
    exact c.map_target (by simp [c])
  · intro q hq
    have hProjection := toricRealRayProjection_chart r i k hk q hq
    have hCoord : c (toricRealRayProjection r q).val = realRayScaleCoordinates k 0 (c q.val) := by
      rw [hProjection]
      exact c.right_inv (by simp [c])
    apply Subtype.ext
    change toricRealVertexMap i (replaceNormal k (c (toricRealRayProjection r q).val) (c q.val k)) = q.val
    rw [hCoord]
    have he : replaceNormal k (realRayScaleCoordinates k 0 (c q.val)) (c q.val k) = c q.val := by
      funext j
      by_cases hj : j = k
      · subst j
        simp [replaceNormal]
      · simp [replaceNormal, realRayScaleCoordinates, hj]
    rw [he]
    exact c.left_inv hq
  · intro p hp
    let z := replaceNormal k (c p.1.val) p.2
    have hCoord : c (g p).val = z := c.right_inv (by simp [c])
    have hSrc : (g p).val ∈ c.source := c.map_target (by simp [c])
    have hp0 := divisorCoordinate_zero r i k hk p.1 hp
    apply Prod.ext
    · apply Subtype.ext
      change (toricRealRayProjection r (g p)).val = p.1.val
      rw [toricRealRayProjection_chart r i k hk _ hSrc, hCoord]
      have he : realRayScaleCoordinates k 0 z = c p.1.val := by
        funext j
        by_cases hj : j = k
        · subst j
          simp only [realRayScaleCoordinates, ite_true, zero_mul]
          exact hp0.symm
        · simp [z, realRayScaleCoordinates, replaceNormal, hj]
      rw [he]
      exact c.left_inv (show p.1.val ∈ c.source from hp)
    · change c (g p).val k = p.2
      rw [hCoord]
      simp [z, replaceNormal]
  · exact (toricRealRayProjection_continuous r).continuousOn.prodMk
      ((continuous_apply k).comp_continuousOn hC₁)
  · have hG : ContinuousOn (fun p : D r × ℝ => toricRealVertexMap i (replaceNormal k (c p.1.val) p.2)) T :=
      (vertexMap_continuous i).comp_continuousOn ((replaceNormal_continuous k).comp_continuousOn
        (hC₂.prodMk continuous_snd.continuousOn))
    exact Topology.IsEmbedding.subtypeVal.isInducing.continuousOn_iff.mpr hG

@[simp] theorem toricRealRayProductChart_apply (r : Fin 6) (i : MaximalChart) (k : Fin 3)
    (hk : chartFacet i k = r) (q : N r) :
    toricRealRayProductChart r i k hk q = (toricRealRayProjection r q, toricRealVertexChart i q.val k) := rfl

/-- Each normal chart has a scalar transition depending on the base point alone. -/
def toricRealRayTransition (i j : MaximalChart) (k l : Fin 3) {r : Fin 6} (p : D r) : ℝ :=
  ∏ m ∈ Finset.univ.erase k, toricRealVertexChart i p.val m ^ chartCoordinates i (dualCharacter j l) m

/-- Overlapping product charts have linear fiber transitions. -/
theorem toricRealRayTransition_formula (r : Fin 6) (i j : MaximalChart) (k l : Fin 3)
    (hk : chartFacet i k = r) (hl : chartFacet j l = r) (q : N r)
    (hi : q.val ∈ (toricRealVertexChart i).source) (hj : q.val ∈ (toricRealVertexChart j).source) :
    toricRealVertexChart j q.val l =
      toricRealVertexChart i q.val k * toricRealRayTransition i j k l (toricRealRayProjection r q) := by
  let z := toricRealVertexChart i q.val
  let w := toricRealVertexChart j q.val
  have hEq : toricRealVertexMap i z = toricRealVertexMap j w :=
    ((toricRealVertexChart i).left_inv hi).trans ((toricRealVertexChart j).left_inv hj).symm
  have h := toricRealVertexMap_overlap_sharedRay i j z w hEq (hk.trans hl.symm) l
  have hCoord : toricRealVertexChart i (toricRealRayProjection r q).val = realRayScaleCoordinates k 0 z := by
    rw [toricRealRayProjection_chart r i k hk q hi]
    exact (toricRealVertexChart i).right_inv (by simp)
  have hProd : toricRealRayTransition i j k l (toricRealRayProjection r q) =
      ∏ m ∈ Finset.univ.erase k, z m ^ chartCoordinates i (dualCharacter j l) m := by
    unfold toricRealRayTransition
    rw [hCoord]
    apply Finset.prod_congr rfl
    intro m hm
    simp [realRayScaleCoordinates, (Finset.mem_erase.mp hm).1]
  change w l = z k * toricRealRayTransition i j k l (toricRealRayProjection r q)
  rw [hProd]
  simpa only [ite_true] using h

/-- The transition coefficients are nowhere zero on a shared-ray base overlap. -/
theorem toricRealRayTransition_ne_zero (r : Fin 6) (i j : MaximalChart) (k l : Fin 3)
    (hk : chartFacet i k = r) (hl : chartFacet j l = r) (p : D r)
    (hi : p.val ∈ (toricRealVertexChart i).source) (hj : p.val ∈ (toricRealVertexChart j).source) :
    toricRealRayTransition i j k l p ≠ 0 := by
  let z := replaceNormal k (toricRealVertexChart i p.val) 1
  let q : N r := ⟨toricRealVertexMap i z, ⟨i, k, z, hk, rfl⟩⟩
  let c := toricRealRayProductChart r i k hk
  have hT : (p, (1 : ℝ)) ∈ c.target := hi
  have hQ : c.symm (p, 1) = q := rfl
  have hRight : c q = (p, 1) := hQ ▸ c.right_inv hT
  have hP : toricRealRayProjection r q = p := congrArg Prod.fst hRight
  have hI : q.val ∈ (toricRealVertexChart i).source := (toricRealVertexChart i).map_target (by simp)
  have hJ : q.val ∈ (toricRealVertexChart j).source :=
    (toricRealRayProjection_mem_chart_iff r j l hl q).mp (hP.symm ▸ hj)
  have hZ : toricRealVertexChart i q.val k = 1 := congrArg Prod.snd hRight
  have h₁ := toricRealRayTransition_formula r i j k l hk hl q hI hJ
  have h₂ := toricRealRayTransition_formula r j i l k hl hk q hJ hI
  intro h0
  rw [hP, h0, mul_zero] at h₁
  rw [hZ, h₁, zero_mul] at h₂
  exact one_ne_zero h₂

end

end Uniruledness.AbelianCover
