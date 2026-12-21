import Uniruledness.AbelianCover.ToricAmbientIntersectionLocalSums

/-!
# Global reciprocity for actual curves cut out by a section and a principal divisor
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Classical Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance ambientGlobalIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance ambientGlobalProper : IsProper (toricStructureMap K) := toricStructureMap_proper K
local instance ambientGlobalNoetherian : IsNoetherian (toricScheme K) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  letI := toricScheme_compactSpace K
  exact AlgebraicGeometry.IsNoetherian.mk

set_option backward.isDefEq.respectTransparency false in
theorem closedImmersion_cycle_zero_of_not_codimTwo
    {S : Scheme.{u}} [IsIntegral S] [IsNoetherian S]
    (c : S ⟶ toricScheme K) [IsClosedImmersion c]
    (hCodim : ∀ z : S, coheight z = 1 → coheight (c z) = 2)
    (D : AlgebraicCycle S ℤ)
    (hD : ∀ z, D z ≠ 0 → coheight z = 1) (x : toricScheme K) (hx : coheight x ≠ 2) :
    AlgebraicCycle.map c (fun _ => ()) (fun _ => ()) D x = 0 := by
  by_cases hRange : x ∈ Set.range c
  · obtain ⟨z,rfl⟩ := hRange
    rw [closedImmersion_cycle_map_apply_image c (residueDegree_one_closedImmersion c)]
    by_contra h
    exact hx (hCodim z (hD z h))
  · exact closedImmersion_cycle_map_apply_outside c D x hRange

variable (v : (toricScheme K).functionField) (b : ToricLineBundle K) (s : Γ(b.toModule,⊤))
    (hs : schemeGlobalSectionPullback (𝟙 (toricScheme K)) b.toModule s ≠ 0)
    (hAvoid : ∀ y : toricScheme K, coheight y = 1 → ¬rationalFunctionUnitAt v y →
      toricSectionNonvanishesAt K b s y)

set_option backward.isDefEq.respectTransparency false in
theorem toricAmbientPrincipalComponent_cycle_zero_of_not_codimTwo
    (y : ToricAmbientPrincipalSupport K v) (x : toricScheme K) (hx : coheight x ≠ 2) :
    toricAmbientPrincipalComponent_cycle K v b s hAvoid y x = 0 := by
  let hy := toricAmbientPrincipalSupport_codimOne K v y
  let S := toricAmbientPrincipalComponent K v y
  letI := S.integral
  letI := S.noetherian
  letI := S.closedImmersion
  let D := toricAmbientPrincipalComponent_sectionWeil K v b s hAvoid y
  apply closedImmersion_cycle_zero_of_not_codimTwo K S.inclusion
    (fun z => (toricPrimeDivisorSurface_codimOne_iff K y.val hy z).mp) D.val _ x hx
  intro z hz
  have hD := D.property
  rw [AlgebraicCycle.mem_weilDivisors] at hD
  exact hD hz

set_option backward.isDefEq.respectTransparency false in
theorem toricAmbientSectionComponent_cycle_zero_of_not_codimTwo
    (y : ToricAmbientSectionSupport K b s hs) (x : toricScheme K) (hx : coheight x ≠ 2) :
    toricAmbientSectionComponent_cycle K v b s hs hAvoid y x = 0 := by
  let hy := toricAmbientSectionSupport_codimOne K b s hs y
  let S := toricAmbientSectionComponent K b s hs y
  letI := S.integral
  letI := S.noetherian
  letI := S.closedImmersion
  let w := toricAmbientSectionComponent_rationalFunction K v b s hs hAvoid y
  apply closedImmersion_cycle_zero_of_not_codimTwo K S.inclusion
    (fun z => (toricPrimeDivisorSurface_codimOne_iff K y.val hy z).mp) (rationalFunctionCycle w) _ x hx
  intro z hz
  by_contra h
  exact hz (Scheme.ord_eq_zero_of_coheight_neq_one h w)

set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The two actual one-cycles from intersecting a common nef section
and a principal divisor agree at every point of the threefold. -/
theorem toricAmbientIntersection_reciprocity (hv : v ≠ 0) :
    toricAmbientPrincipalSectionIntersection K v b s hAvoid =
      toricAmbientSectionPrincipalIntersection K v b s hs hAvoid := by
  apply Function.locallyFinsuppWithin.ext
  intro x
  by_cases hx : coheight x = 2
  · obtain ⟨f,g,hf,hg,hRatio,hProper,hSum⟩ :=
      exists_toricAmbientSection_localIntersection K b s hs v hv hAvoid x hx
    rw [toricAmbientPrincipalSectionIntersection_apply_localSum K v b s hAvoid x hx f g hf hg hRatio,
      toricAmbientSectionPrincipalIntersection_apply_localSum K v b s hs hAvoid x hx f g hf hg hRatio hProper]
    exact hSum
  · have hL : toricAmbientPrincipalSectionIntersection K v b s hAvoid x = 0 := by
      simp only [toricAmbientPrincipalSectionIntersection,Function.locallyFinsuppWithin.coe_sum,
        Finset.sum_apply,Function.locallyFinsuppWithin.coe_zsmul,zsmul_eq_mul]
      apply Finset.sum_eq_zero
      intro y _
      change Scheme.ord v y.val * toricAmbientPrincipalComponent_cycle K v b s hAvoid y x = 0
      rw [toricAmbientPrincipalComponent_cycle_zero_of_not_codimTwo K v b s hAvoid y x hx,mul_zero]
    have hR : toricAmbientSectionPrincipalIntersection K v b s hs hAvoid x = 0 := by
      simp only [toricAmbientSectionPrincipalIntersection,Function.locallyFinsuppWithin.coe_sum,
        Finset.sum_apply,Function.locallyFinsuppWithin.coe_zsmul,zsmul_eq_mul]
      apply Finset.sum_eq_zero
      intro y _
      change (toricPulledBackSectionCartier K (𝟙 (toricScheme K)) b s hs).toCycle y.val *
        toricAmbientSectionComponent_cycle K v b s hs hAvoid y x = 0
      rw [toricAmbientSectionComponent_cycle_zero_of_not_codimTwo K v b s hs hAvoid y x hx,mul_zero]
    exact hL.trans hR.symm

/-- Both cycles lie in the actual one-cycle subgroup. -/
theorem toricAmbientPrincipalSectionIntersection_mem_curveCycles :
    toricAmbientPrincipalSectionIntersection K v b s hAvoid ∈ toricGeometricCurveCycles K := by
  unfold toricAmbientPrincipalSectionIntersection
  apply (toricGeometricCurveCycles K).sum_mem
  intro y _
  apply (toricGeometricCurveCycles K).zsmul_mem
  exact (toricSurfaceWeilCycleMap K (toricAmbientPrincipalComponent K v y)
    (toricAmbientPrincipalComponent_sectionWeil K v b s hAvoid y)).property

theorem toricAmbientSectionPrincipalIntersection_mem_curveCycles :
    toricAmbientSectionPrincipalIntersection K v b s hs hAvoid ∈ toricGeometricCurveCycles K := by
  unfold toricAmbientSectionPrincipalIntersection
  apply (toricGeometricCurveCycles K).sum_mem
  intro y _
  apply (toricGeometricCurveCycles K).zsmul_mem
  exact toricSurfacePrincipalCycle_mem_curveCycles K (toricAmbientSectionComponent K b s hs y)
    (toricAmbientSectionComponent_rationalFunction K v b s hs hAvoid y)

include hs in
/-- The reversed cycle is an actual rational equivalence, so the
intersection in either order vanishes in the full curve Chow group. -/
theorem toricAmbientPrincipalSectionIntersection_chow_zero (hv : v ≠ 0) :
    toricCurveChowClass K ⟨toricAmbientPrincipalSectionIntersection K v b s hAvoid,
      toricAmbientPrincipalSectionIntersection_mem_curveCycles K v b s hAvoid⟩ = 0 := by
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  change toricAmbientPrincipalSectionIntersection K v b s hAvoid ∈ toricCurveRationalRelations K
  rw [toricAmbientIntersection_reciprocity K v b s hs hAvoid hv]
  unfold toricAmbientSectionPrincipalIntersection
  apply (toricCurveRationalRelations K).sum_mem
  intro y _
  apply (toricCurveRationalRelations K).zsmul_mem
  exact AddSubgroup.subset_closure ⟨toricAmbientSectionComponent K b s hs y,
    toricAmbientSectionComponent_rationalFunction K v b s hs hAvoid y,rfl⟩

end

end Uniruledness.AbelianCover
