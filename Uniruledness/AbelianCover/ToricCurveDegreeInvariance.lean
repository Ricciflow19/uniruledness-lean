import Uniruledness.AbelianCover.ToricSurfaceCurveDegreeRelations
import Uniruledness.AbelianCover.IsomorphicCurveOrders

/-!
# Intrinsic degrees depend only on the actual curve point
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    {X Y : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsIntegral Y] [IsNoetherian Y]
    (e : X ⟶ Y) [IsIso e] (g : Y ⟶ toricScheme K)
    (f : Y ⟶ Spec (CommRingCat.of K)) [IsProper f]
    (hX : ∀ x : X, coheight x ≤ 1) (hY : ∀ y : Y, coheight y ≤ 1)
    (b : ToricLineBundle K)
    (hb : 0 ≤ b.coordinates.x ∧ 0 ≤ b.coordinates.y ∧ 0 ≤ b.coordinates.z)

set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pulling a nef toric line along an isomorphism preserves the
ordinary curve degree. -/
theorem toricNefCurvePullbackDegree_iso :
    toricNefCurvePullbackDegree K (e ≫ g) (e ≫ f) hX b hb =
      toricNefCurvePullbackDegree K g f hY b hb := by
  classical
  let x := genericPoint X
  let y := g (e x)
  obtain ⟨s,hs⟩ := exists_toricNefSection_nonvanishing K b hb ({y} : Finset (toricScheme K))
  have hNonvanish : toricSectionNonvanishesAt K b s y := hs y (Finset.mem_singleton_self _)
  have hS := toricGlobalSectionPullback_ne_zero_of_nonvanishing K g b s (e x) hNonvanish
  have hT := toricGlobalSectionPullback_ne_zero_of_nonvanishing K (e ≫ g) b s x hNonvanish
  let DX := (toricPulledBackSectionCartier K (e ≫ g) b s hT).toCycle
  let DY := (toricPulledBackSectionCartier K g b s hS).toCycle
  have hPoint (z : X) : DX z = DY (e z) := by
    dsimp only [DX,DY]
    rw [toricSectionLocalEquation_cycle K (e ≫ g) b s hT,
      toricSectionLocalEquation_cycle K g b s hS,
      ← toricSectionLocalEquation_stalkMap K g b s e z,
      ← dominantFunctionFieldMap_stalk e z,
      schemeOrder_iso_pullback]
  have hMap : AlgebraicCycle.map e (fun _ => ()) (fun _ => ()) DX = DY := by
    ext z
    obtain ⟨w,rfl⟩ := (inferInstance : Surjective e).surj z
    rw [closedImmersion_cycle_map_apply_image e (residueDegree_one_closedImmersion e)]
    exact hPoint w
  have hZ := toricPulledBackSectionCartier_mem_zeroCycles K (e ≫ g) b s hT hX
  have hDeg := closedImmersion_zeroCycle_degree K e f DX hZ
  rw [hMap] at hDeg
  rw [toricNefCurvePullbackDegree_common_section K (e ≫ g) b (e ≫ f) hX hb s hT,
    toricNefCurvePullbackDegree_common_section K g b f hY hb s hS]
  exact hDeg.symm

/-- The intrinsic degree respects equality of the curve and structure maps. -/
theorem toricNefCurvePullbackDegree_congr
    (g' : Y ⟶ toricScheme K) (f' : Y ⟶ Spec (CommRingCat.of K)) [IsProper f']
    (hg : g = g') (hf : f = f') :
    toricNefCurvePullbackDegree K g f hY b hb =
      toricNefCurvePullbackDegree K g' f' hY b hb := by
  subst g'
  subst f'
  rfl

variable (C D : ToricIntegralClosedCurve K)

set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Two integral closed curves with the same generic image have the
same intrinsic nef degree. -/
theorem toricClosedCurveNefDegree_eq_of_genericImage
    (h : C.genericImage K = D.genericImage K) :
    toricClosedCurveNefDegree K C b hb = toricClosedCurveNefDegree K D b hb := by
  letI := C.integral
  letI := C.noetherian
  letI := C.closedImmersion
  letI := C.proper K
  letI := D.integral
  letI := D.noetherian
  letI := D.closedImmersion
  letI := D.proper K
  have hRange : Set.range C.inclusion = Set.range D.inclusion := by
    rw [closedImmersion_range_eq_genericClosure C.inclusion,
      closedImmersion_range_eq_genericClosure D.inclusion]
    change closure ({C.genericImage K} : Set (toricScheme K)) = closure {D.genericImage K}
    rw [h]
  obtain ⟨i,hi⟩ := closedImmersion_exists_lift_of_range_subset D.inclusion C.inclusion hRange.le
  letI : IsClosedImmersion (i ≫ D.inclusion) := hi.symm ▸ inferInstanceAs (IsClosedImmersion C.inclusion)
  letI : IsClosedImmersion i := IsClosedImmersion.of_comp i D.inclusion
  letI : Surjective i := ⟨fun x => by
    obtain ⟨y,hy⟩ := hRange.symm ▸ Set.mem_range_self (f := D.inclusion) x
    refine ⟨y,D.inclusion.isClosedEmbedding.injective ?_⟩
    exact (congrArg (fun f : C.toScheme ⟶ toricScheme K => f y) hi).trans hy⟩
  letI : IsIso i := isIso_of_isClosedImmersion_of_surjective i
  unfold toricClosedCurveNefDegree
  change toricNefCurvePullbackDegree K C.inclusion (C.inclusion ≫ toricStructureMap K) _ b hb =
    toricNefCurvePullbackDegree K D.inclusion (D.inclusion ≫ toricStructureMap K) _ b hb
  have hF : C.inclusion ≫ toricStructureMap K = i ≫ (D.inclusion ≫ toricStructureMap K) := by
    rw [← Category.assoc,hi]
  exact (toricNefCurvePullbackDegree_congr K C.inclusion (C.inclusion ≫ toricStructureMap K)
      C.coheight_le_one b hb (i ≫ D.inclusion) (i ≫ (D.inclusion ≫ toricStructureMap K))
      hi.symm hF).trans (toricNefCurvePullbackDegree_iso K i D.inclusion
      (D.inclusion ≫ toricStructureMap K) C.coheight_le_one D.coheight_le_one b hb)

end

end Uniruledness.AbelianCover
