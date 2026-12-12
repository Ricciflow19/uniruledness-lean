import Uniruledness.AbelianCover.CanonicalCubeRationalRange
import Uniruledness.AbelianCover.ExplicitTransverseMixedSectionField
import Uniruledness.AbelianCover.MixedCanonicalFractionLattice
import Uniruledness.AbelianCover.ToricCoverRationalCanonicalVolume

/-!
# The actual canonical lattice on an explicit transverse normalization chart
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Module Opposite Uniruledness.AppendixA
open scoped BigOperators TensorProduct

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance transverseCanonicalBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev X := toricScheme K
private abbrev F := (X K).functionField

local instance transverseCanonicalBaseGround : Algebra K (F K) := (hBranchGroundFieldMap K).toAlgebra

variable [CharZero (F K)]

private abbrev L := KummerField (hBranchRatio K)
private abbrev f := toricStructureMap K

local instance transverseCanonicalGround : Algebra K (L K) := normalizationFieldGroundAlgebra K (X K) (L K) (f K)
local instance transverseCanonicalGroundSMul : SMul K (L K) := (transverseCanonicalGround K).toSMul
local instance transverseCanonicalExtensionSMul : SMul (F K) (L K) :=
  (inferInstance : Algebra (F K) (L K)).toSMul
local instance transverseCanonicalTower : IsScalarTower K (F K) (L K) :=
  IsScalarTower.of_algebraMap_eq (R := K) (S := F K) (A := L K)
    (fun r => RingHom.congr_fun (normalizationFieldGroundHom_explicitKummer K) r)

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

private abbrev W := ⋀[L K]^3 Ω[L K⁄K]
private abbrev V := RelativeCanonicalCube K (L K) 3

private def cube (w : W K) : V K := w ⊗ₜ[L K] (w ⊗ₜ[L K] w)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The rational image of the actual affine canonical cube is generated
by the branch-corrected toric volume over its regular section ring. -/
theorem ExplicitBranchTransverseChart.canonicalCubeRange {i : MaximalChart}
    (C : ExplicitBranchTransverseChart K i) :
    letI := C.chartOpenImmersion
    let U := C.chart ''ᵁ ⊤
    letI := C.ground
    letI := C.nonemptyOpen K
    Set.range (normalizationCanonicalCubeRationalMap K (X K) (L K) (f K) 3 U) =
      Set.range (fun a : C.mixedRing K => C.mixedFieldAlgHom K a • toricBranchCorrectedVolume K i) := by
  letI := C.chartOpenImmersion
  let U := C.chart ''ᵁ ⊤
  letI := C.ground
  letI := C.nonemptyOpen K
  letI := C.etaleCoordinates
  let A := C.ring
  let s := C.branchSections
  let P := C.mixedRing K
  let m := C.mixedFieldAlgHom K
  letI : Algebra A (F K) := (C.functionFieldMap K).toAlgebra
  letI : Algebra A (L K) := ((algebraMap (F K) (L K)).comp (C.functionFieldMap K)).toAlgebra
  letI : SMul A (L K) := (inferInstance : Algebra A (L K)).toSMul
  letI : Algebra P (L K) := m.toRingHom.toAlgebra
  letI : IsScalarTower K A (F K) :=
    IsScalarTower.of_algebraMap_eq (fun r => (C.functionFieldMap_constant K r).symm)
  letI : IsScalarTower A (F K) (L K) := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower K A (L K) := IsScalarTower.of_algebraMap_eq (fun k => by
    change algebraMap K (L K) k = algebraMap (F K) (L K) (C.functionFieldMap K (algebraMap K A k))
    rw [C.functionFieldMap_constant, IsScalarTower.algebraMap_apply K (F K) (L K)] <;> rfl)
  letI : IsScalarTower K P (L K) := IsScalarTower.of_algebraMap_eq (fun k => (m.commutes k).symm)
  letI : IsScalarTower A P (L K) := IsScalarTower.of_algebraMap_eq (fun a => (C.mixedFieldAlgHom_coeff K a).symm)
  letI : IsFractionRing P (L K) := C.mixedField_isFractionRing K
  letI : IsDomain P := Function.Injective.isDomain m.toRingHom (IsFractionRing.injective P (L K))
  letI : Module P (V K) := Module.compHom (V K) (algebraMap P (L K))
  have hs (j : Fin 4) : algebraMap P (L K) (algebraMap A P (s j)) =
      algebraMap (F K) (L K) (hBranchFunctionFieldValue K i j) := by
    change m (algebraMap A P (s j)) = _
    rw [C.mixedFieldAlgHom_coeff, C.functionFieldMap_branch]
  have hs₀ (j : Fin 4) : algebraMap A P (s j) ≠ 0 := by
    intro hz
    have h := hs j
    rw [hz, map_zero] at h
    exact (hBranchFunctionFieldValue_ne_zero K i j) ((algebraMap (F K) (L K)).injective (h.symm.trans (map_zero _).symm))
  let b := C.cotangentFrame
  let p := KaehlerDifferential.mapBaseChange K A P
  have hb (j : Fin 3) : KaehlerDifferential.map K K P (L K) (p ((b.baseChange P) j)) =
      KaehlerDifferential.map K K (F K) (L K) (toricRationalRegularBasis K i j) := by
    rw [Basis.baseChange_apply, mapBaseChange_tmul]
    have h : (1 : P) • KaehlerDifferential.map K K A P (b j) =
        KaehlerDifferential.map K K A P (b j) :=
      one_smul P (KaehlerDifferential.map K K A P (b j))
    rw [h, kaehlerDifferential_map_tower K A P (L K),
      ← kaehlerDifferential_map_tower K A (F K) (L K), C.cotangentFrame_rational]
  obtain ⟨c, hc⟩ := mixedCanonicalFractionLattice_eq K A s C.perm C.denominator (L K)
    C.denominator_eq C.coordinates C.active C.coordinate_eq C.unit_off_active C.three_isUnit b hs₀
  let w := exteriorPower.ιMulti (L K) 3 (fractionCotangentBasis K P (L K) c)
  let v := exteriorPower.ιMulti (L K) 3
    (fun j => KaehlerDifferential.map K K P (L K) (p ((b.baseChange P) j)))
  let d := (∏ j : Fin 4, algebraMap A P (s j)) ^ 2
  have hSpan : Submodule.span P ({cube K w} : Set (V K)) =
      Submodule.span P {toricBranchCorrectedVolume K i} := by
    have hLattice : Submodule.span P ({cube K w} : Set (V K)) =
        Submodule.span P {((algebraMap P (L K) d)⁻¹) • cube K v} := hc
    have hVolume : ((algebraMap P (L K) d)⁻¹) • cube K v = toricBranchCorrectedVolume K i := by
      simp only [d, v, map_pow, map_prod, hs, hb, toricBranchCorrectedVolume, cube] <;> rfl
    rwa [hVolume] at hLattice
  have hm : m = IsScalarTower.toAlgHom K P (L K) := AlgHom.ext fun _ => rfl
  have hw : cotangentOfAlgHom m ∘ c = fractionCotangentBasis K P (L K) c := by
    funext j
    rw [Function.comp_apply, hm, cotangentOfAlgebraMap_apply, fractionCotangentBasis_apply]
  have hRange (y : V K) : Set.range (fun a : P => m a • y) =
      (Submodule.span P {y} : Set (V K)) := by
    ext z
    change (∃ a : P, m a • y = z) ↔ z ∈ Submodule.span P ({y} : Set (V K))
    have h (a : P) : a • y = m a • y := rfl
    simp only [Submodule.mem_span_singleton, h]
  obtain ⟨e, he⟩ := C.mixedSectionFieldEquiv K
  change Set.range (canonicalCubeOfAlgHom 3 (normalizationSectionFieldAlgHom K (X K) (L K) (f K) U)) = _
  rw [← he, canonicalCubeOfAlgHom_range_comp_equiv, canonicalCubeOfAlgHom_range_of_basis c, hw]
  change Set.range (fun a : P => m a • cube K w) = Set.range (fun a : P => m a • toricBranchCorrectedVolume K i)
  rw [hRange, hRange, hSpan]

set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The local image of the actual canonical cube is the regular
normalization coefficient lattice generated by the pullback Cartier
frame in the common rational volume. -/
theorem ExplicitBranchTransverseChart.canonicalCubeRange_common {i : MaximalChart}
    (C : ExplicitBranchTransverseChart K i) :
    letI := C.chartOpenImmersion
    let U := C.chart ''ᵁ ⊤
    letI := C.ground
    letI := C.nonemptyOpen K
    Set.range (normalizationCanonicalCubeRationalMap K (X K) (L K) (f K) 3 U) =
      Set.range (fun a : C.mixedRing K => C.mixedFieldAlgHom K a •
        (algebraMap (F K) (L K) (canonicalCubeRationalFrame K i) • toricCoverCommonCanonicalCubeVolume K)) := by
  letI := C.chartOpenImmersion
  let U := C.chart ''ᵁ ⊤
  letI := C.ground
  letI := C.nonemptyOpen K
  let P := C.mixedRing K
  let m := C.mixedFieldAlgHom K
  let A := ChartRing K (chartFacets i)
  let q := algebraMap (F K) (L K)
  let a := q (canonicalCubeRationalFrame K i) • toricCoverCommonCanonicalCubeVolume K
  let e : A →+* P :=
    (algebraMap C.ring P).comp (C.polyRestriction.hom.comp (maximalChartRingEquiv K i).toRingHom)
  have he (b : A) : m (e b) = q (branchLogFaceFieldMap K (maximalFace i) b) := by
    change m (algebraMap C.ring P (C.polyRestriction.hom (maximalChartRingEquiv K i b))) = _
    rw [C.mixedFieldAlgHom_coeff, C.functionFieldMap_poly, hBranchPolynomialFieldMap_maximalChart]
  obtain ⟨u, hu⟩ := toricBranchCorrectedVolume_eq_common K i
  let v : Pˣ := (u.map e.toMonoidHom) ^ 3
  have hv : m (v : P) = q (branchLogFaceFieldMap K (maximalFace i) u ^ 3) := by
    change m (e (u : A) ^ 3) = _
    rw [map_pow, he, map_pow]
  change Set.range (normalizationCanonicalCubeRationalMap K (X K) (L K) (f K) 3 U) =
    Set.range (fun b : P => m b • a)
  rw [C.canonicalCubeRange, hu]
  change Set.range (fun b : P => m b • (q (branchLogFaceFieldMap K (maximalFace i) u ^ 3) • a)) =
    Set.range (fun b : P => m b • a)
  rw [← hv]
  ext z
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨b * (v : P), ?_⟩
    change m (b * (v : P)) • a = m b • m (v : P) • a
    rw [map_mul, mul_smul]
  · rintro ⟨b, rfl⟩
    refine ⟨b * (↑(v⁻¹) : P), ?_⟩
    calc
      _ = m ((b * (↑(v⁻¹) : P)) * (v : P)) • a := by rw [map_mul, mul_smul]
      _ = m b • a := by rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

end

end Uniruledness.AbelianCover
