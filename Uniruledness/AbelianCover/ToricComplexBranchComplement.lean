import Uniruledness.AbelianCover.NormalizationCompactComplexPoints
import Uniruledness.AbelianCover.ToricComplexSimpleConnectedness
import Uniruledness.AbelianCover.ToricSectionZeroScheme
import Uniruledness.AbelianCover.UnramifiedCommonToricPoint

/-!
# The complex complement of the four branch divisors
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Set Topology Uniruledness.AppendixA

noncomputable section

private abbrev C := Spec (CommRingCat.of ℂ)
private abbrev s : C := IsLocalRing.closedPoint ℂ
private abbrev V := Fin 3 → ℂ
private abbrev X := toricScheme ℂ
private abbrev p := toricProjectiveEmbedding ℂ
private abbrev j (i : MaximalChart) := hBranchPolynomialChart ℂ i
private abbrev qPoint (q : toricComplexPoints) := complexProjectiveSchemePoint ToricHomogeneousIndex q.val
private abbrev U (i : MaximalChart) : Set V :=
  {z | ∀ b, MvPolynomial.aeval z (hBranchPolynomialSection ℂ i b) ≠ 0}

/-- Ordinary complex points of an individual branch divisor. -/
def toricComplexBranchDivisor (b : Fin 4) : Set toricComplexPoints :=
  {q | ∃ x : C ⟶ X, x ≫ p = qPoint q ∧ x s ∈ toricSectionZeroSet ℂ (hBranchSection ℂ b)}

/-- Ordinary complex points of the toric base outside all actual branch zero sets. -/
def toricComplexBranchComplement : Set toricComplexPoints :=
  {q | ∃ x : C ⟶ X, x ≫ p = qPoint q ∧
    ∀ b : Fin 4, x s ∉ toricSectionZeroSet ℂ (hBranchSection ℂ b)}

set_option maxRecDepth 3072 in
set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem branch_zero_iff (i : MaximalChart) (b : Fin 4) (z : V) :
    (complexAffinePoint z ≫ j i) s ∈ toricSectionZeroSet ℂ (hBranchSection ℂ b) ↔
      MvPolynomial.aeval z (hBranchPolynomialSection ℂ i b) = 0 := by
  let r := Spec.map (CommRingCat.ofHom (maximalChartRingEquiv ℂ i).toRingHom)
  change maximalChartInclusion ℂ i (r (complexAffinePoint z s)) ∈
    toricSectionZeroSet ℂ (hBranchSection ℂ b) ↔ MvPolynomial.aeval z (hBranchPolynomialSection ℂ i b) = 0
  rw [maximalChartInclusion_mem_toricSectionZeroSet_iff, toricSectionChartZero,
    PrimeSpectrum.mem_zeroLocus, singleton_subset_iff]
  have hs : s = (⊥ : PrimeSpectrum ℂ) := Subsingleton.elim _ _
  rw [hs]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem toricComplexBranchDivisor_chart (i : MaximalChart) (e : V → toricComplexPoints)
    (he : ∀ z, (complexAffinePoint z ≫ j i) ≫ p = qPoint (e z)) (b : Fin 4) (z : V) :
    e z ∈ toricComplexBranchDivisor b ↔ MvPolynomial.aeval z (hBranchPolynomialSection ℂ i b) = 0 := by
  letI : IsClosedImmersion p := toricProjectiveEmbedding_isClosedImmersion ℂ
  constructor
  · rintro ⟨x, hx, h⟩
    have hEq : x = complexAffinePoint z ≫ j i := (cancel_mono p).mp (hx.trans (he z).symm)
    rw [hEq] at h
    exact (branch_zero_iff i b z).mp h
  · intro h
    exact ⟨complexAffinePoint z ≫ j i, he z, (branch_zero_iff i b z).mpr h⟩

theorem toricComplexBranchDivisor_isClosed (b : Fin 4) : IsClosed (toricComplexBranchDivisor b) := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  obtain ⟨i, hi⟩ := toricComplexPoints_exists_mem_vertex_chart q
  obtain ⟨e, hOpen, he, hRange⟩ := toricComplexPoints_has_vertex_chart i
  obtain ⟨z, rfl⟩ : q ∈ range e := (congrArg (fun T => q ∈ T) hRange).mpr hi
  let T := {z : V | MvPolynomial.aeval z (hBranchPolynomialSection ℂ i b) ≠ 0}
  have hz : z ∈ T := fun h => hq ((toricComplexBranchDivisor_chart i e he b z).mpr h)
  have hT : IsOpen T :=
    isOpen_ne_fun (complexPolynomialEvaluation_continuous (hBranchPolynomialSection ℂ i b)) continuous_const
  apply Filter.mem_of_superset ((hOpen.isOpenMap _ hT).mem_nhds (mem_image_of_mem e hz))
  rintro q ⟨w, hw, rfl⟩ h
  exact hw ((toricComplexBranchDivisor_chart i e he b w).mp h)

set_option backward.isDefEq.respectTransparency false in
theorem toricComplexBranchComplement_iff_avoids_divisors (q : toricComplexPoints) :
    q ∈ toricComplexBranchComplement ↔ ∀ b : Fin 4, q ∉ toricComplexBranchDivisor b := by
  letI : IsClosedImmersion p := toricProjectiveEmbedding_isClosedImmersion ℂ
  constructor
  · rintro ⟨x, hx, h⟩ b ⟨y, hy, hY⟩
    have hEq : y = x := (cancel_mono p).mp (hy.trans hx.symm)
    rw [hEq] at hY
    exact h b hY
  · intro h
    obtain ⟨x, hx⟩ := q.property
    exact ⟨x, hx, fun b hB => h b ⟨x, hx, hB⟩⟩

set_option backward.isDefEq.respectTransparency false in
theorem toricComplexBranchComplement_chart (i : MaximalChart) (e : V → toricComplexPoints)
    (he : ∀ z, (complexAffinePoint z ≫ j i) ≫ p = qPoint (e z)) (z : V) :
    e z ∈ toricComplexBranchComplement ↔ z ∈ U i := by
  letI : IsClosedImmersion p := toricProjectiveEmbedding_isClosedImmersion ℂ
  constructor
  · rintro ⟨x, hx, hBranch⟩ b hZero
    have h : x = complexAffinePoint z ≫ j i := (cancel_mono p).mp (hx.trans (he z).symm)
    rw [h] at hBranch
    exact hBranch b ((branch_zero_iff i b z).mpr hZero)
  · intro hz
    refine ⟨complexAffinePoint z ≫ j i, he z, fun b h => ?_⟩
    exact hz b ((branch_zero_iff i b z).mp h)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The global branch complement is open and path connected in the
ordinary complex topology of the toric base. -/
theorem toricComplexBranchComplement_isOpen_isPathConnected :
    IsOpen toricComplexBranchComplement ∧ IsPathConnected toricComplexBranchComplement := by
  choose e hOpen hPoint hRange using toricComplexPoints_has_vertex_chart
  let o := e 0 (fun _ => 1)
  have he (i : MaximalChart) : e i (fun _ => 1) = o := by
    apply Subtype.ext
    apply (complexProjectiveSchemePointsEquiv ToricHomogeneousIndex).injective
    apply Subtype.ext
    let z : V := fun _ => 1
    change qPoint (e i z) = qPoint o
    calc
      _ = (complexAffinePoint z ≫ j i) ≫ p := (hPoint i z).symm
      _ = toricIdentityComplexPoint ≫ p :=
        congrArg (fun x : C ⟶ X => x ≫ p) (complexAffinePoint_one_comp_toricChart i)
      _ = (complexAffinePoint z ≫ j 0) ≫ p :=
        congrArg (fun x : C ⟶ X => x ≫ p) (complexAffinePoint_one_comp_toricChart 0).symm
      _ = _ := hPoint 0 z
  have hOne (i : MaximalChart) : (fun _ => 1) ∈ U i :=
    hBranchPolynomialSection_at_toricIdentity_ne_zero i
  have hEq : toricComplexBranchComplement = ⋃ i : MaximalChart, e i '' U i := by
    ext q
    constructor
    · intro hq
      obtain ⟨i, hi⟩ := toricComplexPoints_exists_mem_vertex_chart q
      obtain ⟨z, rfl⟩ : q ∈ range (e i) := (congrArg (fun T => q ∈ T) (hRange i)).mpr hi
      exact mem_iUnion.mpr ⟨i, z, (toricComplexBranchComplement_chart i (e i) (hPoint i) z).mp hq, rfl⟩
    · intro hq
      obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hq
      exact (toricComplexBranchComplement_chart i (e i) (hPoint i) z).mpr hz
  rw [hEq]
  constructor
  · apply isOpen_iUnion
    intro i
    apply (hOpen i).isOpenMap
    have hU : U i = ⋂ b : Fin 4,
        {z : V | MvPolynomial.aeval z (hBranchPolynomialSection ℂ i b) ≠ 0} := by
      ext z
      simp only [mem_iInter, mem_setOf_eq]
    rw [hU]
    exact isOpen_iInter_of_finite (fun b =>
      isOpen_ne_fun (complexPolynomialEvaluation_continuous (hBranchPolynomialSection ℂ i b)) continuous_const)
  · have ho (i : MaximalChart) : o ∈ e i '' U i := ⟨fun _ => 1, hOne i, he i⟩
    refine ⟨o, mem_iUnion.mpr ⟨0, ho 0⟩, ?_⟩
    intro q hq
    obtain ⟨i, hi⟩ := mem_iUnion.mp hq
    have hPath := (hBranchPolynomialSections_nonvanishing_isPathConnected i).image (hOpen i).continuous
    exact (hPath.joinedIn o (ho i) q hi).mono (subset_iUnion (fun i => e i '' U i) i)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The complex branch complement is dense in the ordinary toric topology. -/
theorem toricComplexBranchComplement_dense : Dense toricComplexBranchComplement := by
  intro q
  obtain ⟨i, hi⟩ := toricComplexPoints_exists_mem_vertex_chart q
  obtain ⟨e, hOpen, he, hRange⟩ := toricComplexPoints_has_vertex_chart i
  obtain ⟨z, rfl⟩ : q ∈ range e := (congrArg (fun T => q ∈ T) hRange).mpr hi
  have hNear : z ∈ closure (U i) := (hBranchPolynomialSections_nonvanishing_isPathConnected_dense i).2 z
  apply map_mem_closure hOpen.continuous hNear
  intro w hw
  exact (toricComplexBranchComplement_chart i e he w).mpr hw

end

end Uniruledness.AbelianCover
