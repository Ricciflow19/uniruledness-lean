import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Local holomorphic inverses for a projected family of cotangent frames
-/

namespace Uniruledness.AbelianCover

open Filter
open scoped Topology

noncomputable section

variable {U V D : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
  [NormedAddCommGroup D] [NormedSpace ℂ D]

set_option maxHeartbeats 3100000 in
/-- A surjection that factors through a projector of the same rank
as its target is an isomorphism on the range of the projector. -/
theorem projector_range_restrict_bijective
    (P : U →L[ℂ] U) (A : U →L[ℂ] V)
    (hAP : A.comp P = A) (hA : Function.Surjective A)
    (hRank : Module.finrank ℂ P.toLinearMap.range = Module.finrank ℂ V) :
    Function.Bijective (A.toLinearMap.domRestrict P.toLinearMap.range) := by
  have hS : Function.Surjective (A.toLinearMap.domRestrict P.toLinearMap.range) := by
    intro v
    obtain ⟨u, hu⟩ := hA v
    refine ⟨⟨P u, u, rfl⟩, ?_⟩
    exact (DFunLike.congr_fun hAP u).trans hu
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hRank).mpr hS, hS⟩

set_option maxHeartbeats 3500000 in
/-- The inverse of such a frame with values in the range of the
projector is the unique projected right inverse. -/
theorem projector_existsUnique_rightInverse
    (P : U →L[ℂ] U) (A : U →L[ℂ] V) (hP : P.comp P = P)
    (hAP : A.comp P = A) (hA : Function.Surjective A)
    (hRank : Module.finrank ℂ P.toLinearMap.range = Module.finrank ℂ V) :
    ∃! B : V →L[ℂ] U, A.comp B = ContinuousLinearMap.id ℂ V ∧ P.comp B = B := by
  let S := P.toLinearMap.range
  let e : S ≃ₗ[ℂ] V := LinearEquiv.ofBijective (A.toLinearMap.domRestrict S)
    (projector_range_restrict_bijective P A hAP hA hRank)
  let B : V →L[ℂ] U := (S.subtype.comp e.symm.toLinearMap).toContinuousLinearMap
  have hB (v : V) : B v = (e.symm v).val := rfl
  refine ⟨B, ⟨?_, ?_⟩, ?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    exact e.apply_symm_apply v
  · apply ContinuousLinearMap.ext
    intro v
    have hr : B v ∈ S := hB v ▸ (e.symm v).property
    obtain ⟨u, hu⟩ := hr
    change P (B v) = B v
    rw [← hu]
    exact DFunLike.congr_fun hP u
  · intro B' hB'
    apply ContinuousLinearMap.ext
    intro v
    have hPv : P (B' v) = B' v := DFunLike.congr_fun hB'.2 v
    let w : S := ⟨B' v, B' v, hPv⟩
    have hW : e w = v := DFunLike.congr_fun hB'.1 v
    exact (congrArg Subtype.val ((e.eq_symm_apply).mpr hW)).trans (hB v).symm

set_option maxHeartbeats 3500000 in
/-- A projected right inverse also gives the original projector when
composed with the frame map in the opposite order. -/
theorem projector_rightInverse_comp
    (P : U →L[ℂ] U) (A : U →L[ℂ] V) (B : V →L[ℂ] U)
    (hAP : A.comp P = A) (hAB : A.comp B = ContinuousLinearMap.id ℂ V) (hPB : P.comp B = B)
    (hA : Function.Surjective A)
    (hRank : Module.finrank ℂ P.toLinearMap.range = Module.finrank ℂ V) :
    B.comp A = P := by
  apply ContinuousLinearMap.ext
  intro u
  let v₁ : P.toLinearMap.range :=
    ⟨B (A u), B (A u), DFunLike.congr_fun hPB (A u)⟩
  let v₂ : P.toLinearMap.range := ⟨P u, u, rfl⟩
  have he : (A.toLinearMap.domRestrict P.toLinearMap.range) v₁ =
      (A.toLinearMap.domRestrict P.toLinearMap.range) v₂ :=
    (DFunLike.congr_fun hAB (A u)).trans (DFunLike.congr_fun hAP u).symm
  exact congrArg Subtype.val ((projector_range_restrict_bijective P A hAP hA hRank).1 he)

private theorem analyticAt_comp_operator {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {A : D → U →L[ℂ] V} {B : D → W →L[ℂ] U} {x : D}
    (hA : AnalyticAt ℂ A x) (hB : AnalyticAt ℂ B x) :
    AnalyticAt ℂ (fun y => (A y).comp (B y)) x :=
  ((ContinuousLinearMap.compL ℂ W U V).analyticAt_bilinear (A x, B x)).comp
    (f := fun y => (A y, B y)) (hA.prod hB)

set_option maxHeartbeats 9500000 in
set_option maxRecDepth 2048 in
/-- The uniquely projected right inverse of a holomorphic family of
fixed-rank frames is holomorphic. -/
theorem analyticAt_projector_rightInverse [CompleteSpace V]
    {A : D → U →L[ℂ] V} {P : D → U →L[ℂ] U} {B : D → V →L[ℂ] U} {x : D}
    (hA : AnalyticAt ℂ A x) (hP : AnalyticAt ℂ P x)
    (hNear : ∀ᶠ y in 𝓝 x,
      (P y).comp (P y) = P y ∧ (A y).comp (P y) = A y ∧ Function.Surjective (A y) ∧
      Module.finrank ℂ (P y).toLinearMap.range = Module.finrank ℂ V ∧
      (A y).comp (B y) = ContinuousLinearMap.id ℂ V ∧ (P y).comp (B y) = B y) :
    AnalyticAt ℂ B x := by
  let B₀ := B x
  let F (y : D) := (A y).comp B₀
  have hF : AnalyticAt ℂ F x := analyticAt_comp_operator hA analyticAt_const
  have hF₀ : F x = 1 := hNear.self_of_nhds.2.2.2.2.1
  have hinv : AnalyticAt ℂ Ring.inverse (F x) := by
    rw [hF₀]
    exact analyticAt_inverse (𝕜 := ℂ) (1 : (V →L[ℂ] V)ˣ)
  let G (y : D) := Ring.inverse (F y)
  have hG : AnalyticAt ℂ G x := hinv.comp hF
  let L (y : D) := (P y).comp (B₀.comp (G y))
  have hL : AnalyticAt ℂ L x := analyticAt_comp_operator hP (analyticAt_comp_operator analyticAt_const hG)
  apply hL.congr
  have hUnits : ∀ᶠ y in 𝓝 x, IsUnit (F y) :=
    hF.continuousAt.eventually (Units.isOpen.eventually_mem (hF₀ ▸ isUnit_one))
  filter_upwards [hNear, hUnits] with y hy hu
  obtain ⟨hPP, hAP, hSurj, hRank, hAB, hPB⟩ := hy
  have hAL : (A y).comp (L y) = ContinuousLinearMap.id ℂ V := by
    change (A y).comp ((P y).comp (B₀.comp (G y))) = _
    rw [← ContinuousLinearMap.comp_assoc, hAP, ← ContinuousLinearMap.comp_assoc]
    exact Ring.mul_inverse_cancel _ hu
  have hPL : (P y).comp (L y) = L y := by
    change (P y).comp ((P y).comp (B₀.comp (G y))) = (P y).comp (B₀.comp (G y))
    rw [← ContinuousLinearMap.comp_assoc, hPP]
  obtain ⟨b, _, hb⟩ := projector_existsUnique_rightInverse (P y) (A y) hPP hAP hSurj hRank
  exact (hb _ ⟨hAL, hPL⟩).trans (hb _ ⟨hAB, hPB⟩).symm

end

end Uniruledness.AbelianCover
