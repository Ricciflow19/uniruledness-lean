import Uniruledness.AbelianCover.BranchAlgebraGround
import Uniruledness.AbelianCover.ExplicitToricKummerSmooth
import Uniruledness.AbelianCover.ExplicitToricNormalizationCharacterCharts

/-!
# Finite projective cotangent modules over the toric vertex chart rings
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential TopologicalSpace Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance vertexBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance vertexChartImmersion (i : MaximalChart) :
    IsOpenImmersion (maximalChartInclusion K i) := maximalChartInclusion_isOpenImmersion K i

variable [CharZero (toricScheme K).functionField]

private abbrev A (i : MaximalChart) := ChartRing K (chartFacets i)
private abbrev B (i : MaximalChart) := BranchAlgebra (hBranchChartSections K i)

set_option warn.classDefReducibility false in
attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

set_option maxHeartbeats 8700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full character algebra over a toric vertex chart is smooth
over the ground field. -/
theorem hBranchVertexAlgebra_smooth (i : MaximalChart) {ζ : (toricScheme K).functionField}
    (hζ : IsPrimitiveRoot ζ 3) : Algebra.Smooth K (B K i) := by
  let f := maximalChartInclusion K i
  let p := toricStructureMap K
  let n := toricKummerCoverMap K (hBranchRatio K)
  let U := f ''ᵁ (⊤ : (faceScheme K (chartFacets i)).Opens)
  let q := Spec.map (CommRingCat.ofHom (algebraMap (A K i) (B K i)))
  let r := Spec.map (CommRingCat.ofHom (algebraMap K (B K i)))
  obtain ⟨e, he⟩ := hBranchNormalization_has_characterChart K i hζ
  have hq : (q ≫ f) ≫ p = r := by
    rw [Category.assoc, maximalChartInclusion_comp_structureMap]
    change Spec.map (CommRingCat.ofHom (algebraMap (A K i) (B K i))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (A K i))) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have he' : e.hom ≫ q ≫ f = (n ∣_ U) ≫ U.ι := he
  have heq : e.hom ≫ r = (n ⁻¹ᵁ U).ι ≫ (n ≫ p) := by
    calc
      e.hom ≫ r = (e.hom ≫ q ≫ f) ≫ p := by rw [Category.assoc e.hom (q ≫ f) p, hq]
      _ = ((n ∣_ U) ≫ U.ι) ≫ p := by rw [he']
      _ = _ := by rw [morphismRestrict_ι, Category.assoc]
  have : Smooth (n ≫ p) := hBranchToricKummerCover_smooth K hζ
  have hSmooth : Smooth (e.hom ≫ r) := heq.symm ▸ (inferInstance : Smooth ((n ⁻¹ᵁ U).ι ≫ (n ≫ p)))
  have : Smooth (e.hom ≫ r) := hSmooth
  have hSmooth' : Smooth (e.inv ≫ (e.hom ≫ r)) := inferInstance
  have hr : Smooth r := by simpa only [Iso.inv_hom_id_assoc] using hSmooth'
  exact RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hr)

set_option maxHeartbeats 5200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The cotangent module of the affine normalization over a toric
vertex is a finite projective module over the base vertex ring. -/
theorem hBranchVertexCotangent_finite_projective (i : MaximalChart) {ζ : (toricScheme K).functionField}
    (hζ : IsPrimitiveRoot ζ 3) :
    Module.Finite (A K i) Ω[B K i⁄K] ∧ Module.Projective (A K i) Ω[B K i⁄K] := by
  have : Algebra.Smooth K (B K i) := hBranchVertexAlgebra_smooth K i hζ
  have : Module.Free (A K i) (B K i) := Module.Free.of_equiv (branchAlgebraCoordinates _).symm
  have : Module.Finite (A K i) (B K i) :=
    Module.Finite.of_surjective (branchAlgebraCoordinates _).symm.toLinearMap
      (branchAlgebraCoordinates _).symm.surjective
  exact ⟨Module.Finite.trans (B K i) Ω[B K i⁄K], Module.Projective.trans (A K i) (B K i) Ω[B K i⁄K]⟩

set_option maxHeartbeats 5200000 in
set_option backward.isDefEq.respectTransparency false in
/-- A finite projective module is a retract of a finite coordinate module. -/
theorem moduleFiniteProjective_exists_finiteFreeRetract
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (hF : Module.Finite R M) [Module.Projective R M] :
    ∃ (m : ℕ) (inclusion : M →ₗ[R] (Fin m → R))
      (projection : (Fin m → R) →ₗ[R] M),
      projection.comp inclusion = LinearMap.id := by
  classical
  obtain ⟨s, hs⟩ := Module.finite_def.mp hF
  let e := Fintype.equivFin s
  let v (j : Fin (Fintype.card s)) : M := (e.symm j).val
  have hRange : Set.range v = (↑s : Set M) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact (e.symm j).property
    · intro hx
      exact ⟨e ⟨x, hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩
  let p := Fintype.linearCombination R v
  have hp : LinearMap.range p = ⊤ := by
    rw [Fintype.range_linearCombination, hRange, hs]
  obtain ⟨l, hl⟩ := p.exists_rightInverse_of_surjective hp
  exact ⟨Fintype.card s, l, p, hl⟩

/-- The vertex cotangent module is a retract of a finite free module
over the base vertex ring. -/
theorem hBranchVertexCotangent_retract_finiteFree (i : MaximalChart) {ζ : (toricScheme K).functionField}
    (hζ : IsPrimitiveRoot ζ 3) :
    ∃ (m : ℕ) (inclusion : Ω[B K i⁄K] →ₗ[A K i] (Fin m → A K i))
      (projection : (Fin m → A K i) →ₗ[A K i] Ω[B K i⁄K]),
      projection.comp inclusion = LinearMap.id := by
  obtain ⟨hF, hP⟩ := hBranchVertexCotangent_finite_projective K i hζ
  exact moduleFiniteProjective_exists_finiteFreeRetract hF

/-- The vertex cotangent module is a retract of a finite free module
over the normalization vertex ring itself. -/
theorem hBranchVertexCotangent_retract_finiteFree_overNormalization
    (i : MaximalChart) {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    ∃ (m : ℕ) (inclusion : Ω[B K i⁄K] →ₗ[B K i] (Fin m → B K i))
      (projection : (Fin m → B K i) →ₗ[B K i] Ω[B K i⁄K]),
      projection.comp inclusion = LinearMap.id := by
  have : Algebra.Smooth K (B K i) := hBranchVertexAlgebra_smooth K i hζ
  exact moduleFiniteProjective_exists_finiteFreeRetract (R := B K i) (M := Ω[B K i⁄K]) inferInstance

end

end Uniruledness.AbelianCover
