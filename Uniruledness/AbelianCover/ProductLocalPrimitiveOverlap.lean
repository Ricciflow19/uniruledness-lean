import Uniruledness.AbelianCover.ProductLocalTwoFormPrimitives
import Uniruledness.AbelianCover.ProductRightCoordinatePullback
import Uniruledness.AbelianCover.ProductChartOneFormPotential

/-!
# Overlap potentials for normalized product primitives
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap Set
open scoped ContDiff Topology

noncomputable section

variable {M N E F I J : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]

private abbrev A {X V L : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (a : L → OpenPartialHomeomorph X V) :=
  fun i j x => fderiv ℂ ((a i).symm.trans (a j)) x

variable (c : I → OpenPartialHomeomorph M E) (d : J → OpenPartialHomeomorph N F)

local notation "P" => holomorphicProductCharts c d
private abbrev Form₁ := (E × F) [⋀^Fin 1]→L[ℝ] ℝ

omit [CompleteSpace E] [CompleteSpace F] in
/-- A primitive on a product with the right factor restricted to one chart,
with zero restriction to the distinguished right fiber. -/
structure NormalizedProductLocalPrimitive (η : closedChartTwoForms P (A P)) (j : J)
    (i₀ : I) (x₀ : E) where
  form : I → E × F → Form₁ (E := E) (F := F)
  smooth : ∀ i, ContDiffOn ℝ ∞ (form i) ((c i).target ×ˢ (d j).target)
  compatible : ∀ i k x, x ∈ ((c i).symm.trans (c k)).source → ∀ y ∈ (d j).target,
    let C := (c i).symm.trans (c k)
    form i (x, y) = (form k (C x, y)).compContinuousLinearMap
      (((fderiv ℂ C x).restrictScalars ℝ).prodMap (ContinuousLinearMap.id ℝ F))
  exactness : ∀ i z, z ∈ (c i).target ×ˢ (d j).target → extDeriv (form i) z = η.val (i, j) z
  zero_on_fiber : ∀ y ∈ (d j).target, ∀ v : F, form i₀ (x₀, y) (fun _ => (0, v)) = 0

variable {c d}

set_option maxHeartbeats 20000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The difference of two normalized local primitives is the differential
of a function on their overlap, normalized on the same vertical fiber. -/
theorem exists_productLocalPrimitive_overlapPotential [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    (s : M → I) (hs : ∀ p, p ∈ (c (s p)).source)
    (hc : ∀ i k u, u ∈ ((c i).symm.trans (c k)).source → AnalyticAt ℂ ((c i).symm.trans (c k)) u)
    (hd : ∀ j l u, u ∈ ((d j).symm.trans (d l)).source → AnalyticAt ℂ ((d j).symm.trans (d l)) u)
    {η : closedChartTwoForms P (A P)} {j k : J} (o : M)
    (α : NormalizedProductLocalPrimitive c d η j (s o) (c (s o) o))
    (β : NormalizedProductLocalPrimitive c d η k (s o) (c (s o) o)) :
    let U := (d j).symm.trans (d k)
    ∃ g : M × F → ℝ, (∀ y, g (o, y) = 0) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun z : E × F => g ((c i).symm z.1, z.2)) ((c i).target ×ˢ U.source)) ∧
      ∀ i z, z ∈ (c i).target ×ˢ U.source →
        ofSubsingleton ℝ (E × F) ℝ (0 : Fin 1)
          (fderiv ℝ (fun w : E × F => g ((c i).symm w.1, w.2)) z) =
          α.form i z - productRightCoordinateFormPullback U (β.form i) z := by
  let U := (d j).symm.trans (d k)
  let V := U.source
  let B (i : I) := productRightCoordinateFormPullback U (β.form i)
  let δ (i : I) (z : E × F) := α.form i z - B i z
  let L := ofSubsingletonLIE (𝕜 := ℝ) (E := E × F) (F := ℝ) (0 : Fin 1)
  let θ (i : I) (z : E × F) := L.symm (δ i z)
  have hZ (i : I) (z : E × F) (hz : z ∈ (c i).target ×ˢ V) :
      productRightCoordinateMap U z ∈ (c i).target ×ˢ (d k).target :=
    ⟨hz.1, (d k).map_source hz.2.2⟩
  have hOpen (i : I) : IsOpen ((c i).target ×ˢ V) := (c i).open_target.prod U.open_source
  have hα (i : I) : ContDiffOn ℝ ∞ (α.form i) ((c i).target ×ˢ V) :=
    (α.smooth i).mono (fun _ hz => ⟨hz.1, hz.2.1⟩)
  have hB (i : I) : ContDiffOn ℝ ∞ (B i) ((c i).target ×ˢ V) := by
    intro z hz
    have hβ := (β.smooth i).contDiffAt (((c i).open_target.prod (d k).open_target).mem_nhds (hZ i z hz))
    exact (productRightCoordinateFormPullback_contDiffAt (hd j k z.2 hz.2) hβ).contDiffWithinAt
  have hθ (i : I) : ContDiffOn ℝ ∞ (θ i) ((c i).target ×ˢ V) :=
    L.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn ((hα i).sub (hB i))
  have hAlt (i : I) (z : E × F) : ofSubsingleton ℝ (E × F) ℝ (0 : Fin 1) (θ i z) = δ i z :=
    L.apply_symm_apply _
  have hBC (i l : I) (x : E) (hx : x ∈ ((c i).symm.trans (c l)).source) (y : F) (hy : y ∈ V) :
      let C := (c i).symm.trans (c l)
      B i (x, y) = (B l (C x, y)).compContinuousLinearMap
        (((fderiv ℂ C x).restrictScalars ℝ).prodMap (ContinuousLinearMap.id ℝ F)) := by
    let C := (c i).symm.trans (c l)
    let H := ((fderiv ℂ C x).restrictScalars ℝ).prodMap (ContinuousLinearMap.id ℝ F)
    let D := (ContinuousLinearMap.id ℝ E).prodMap ((fderiv ℂ U y).restrictScalars ℝ)
    have hD₁ : fderiv ℝ (productRightCoordinateMap U) (x, y) = D :=
      (productRightCoordinateMap_hasFDerivAt (hd j k y hy)).fderiv
    have hD₂ : fderiv ℝ (productRightCoordinateMap U) (C x, y) = D :=
      (productRightCoordinateMap_hasFDerivAt (hd j k y hy)).fderiv
    have hBase : β.form i (x, U y) = (β.form l (C x, U y)).compContinuousLinearMap H :=
      β.compatible i l x hx (U y) ((d k).map_source hy.2)
    change (β.form i (x, U y)).compContinuousLinearMap (fderiv ℝ (productRightCoordinateMap U) (x, y)) =
      ((β.form l (C x, U y)).compContinuousLinearMap
        (fderiv ℝ (productRightCoordinateMap U) (C x, y))).compContinuousLinearMap H
    rw [hD₁, hD₂, hBase]
    rfl
  have hCompat (i l : I) (x : E) (hx : x ∈ ((c i).symm.trans (c l)).source) (y : F) (hy : y ∈ V) :
      let C := (c i).symm.trans (c l)
      θ i (x, y) = (θ l (C x, y)).comp
        (((fderiv ℂ C x).restrictScalars ℝ).prodMap (ContinuousLinearMap.id ℝ F)) := by
    let C := (c i).symm.trans (c l)
    let H := ((fderiv ℂ C x).restrictScalars ℝ).prodMap (ContinuousLinearMap.id ℝ F)
    have ha : α.form i (x, y) = (α.form l (C x, y)).compContinuousLinearMap H :=
      α.compatible i l x hx y hy.1
    have hβ : B i (x, y) = (B l (C x, y)).compContinuousLinearMap H := hBC i l x hx y hy
    apply ContinuousLinearMap.ext
    intro v
    change θ i (x, y) v = θ l (C x, y) (H v)
    have hVec := congrArg (fun w : Form₁ (E := E) (F := F) => w (fun _ => v))
      ((congrArg₂ (· - ·) ha hβ).trans
        ((compContinuousLinearMapₗ H).map_sub (α.form l (C x, y)) (B l (C x, y))).symm)
    change δ i (x, y) (fun _ => v) = δ l (C x, y) (fun _ => H v) at hVec
    rw [← hAlt, ← hAlt] at hVec
    exact hVec
  have hClosed (i : I) (z : E × F) (hz : z ∈ (c i).target ×ˢ V) :
      extDeriv (fun w => ofSubsingleton ℝ (E × F) ℝ (0 : Fin 1) (θ i w)) z = 0 := by
    simp only [hAlt]
    have hEq : δ i = α.form i + (-1 : ℝ) • B i := by
      funext w
      change α.form i w - B i w = α.form i w + (-1 : ℝ) • B i w
      exact (sub_eq_add_neg _ _).trans
        (congrArg (α.form i w + ·) (neg_one_smul ℝ (B i w)).symm)
    have ha := (α.exactness i z ⟨hz.1, hz.2.1⟩)
    have hβD := ((β.smooth i).contDiffAt
      (((c i).open_target.prod (d k).open_target).mem_nhds (hZ i z hz))).differentiableAt (by simp)
    have hβ := productRightCoordinateFormPullback_extDeriv (hd j k z.2 hz.2) hβD
    have hVal := β.exactness i (productRightCoordinateMap U z) (hZ i z hz)
    have hComp := productRightCoordinateFormPullback_eq_at hc hd
      ⟨η.val, η.property.1⟩ i j k (z := z) hz.1 hz.2
    have hβEq : extDeriv (B i) z = η.val (i, j) z :=
      hβ.trans ((congrArg (fun a => a.compContinuousLinearMap (fderiv ℝ (productRightCoordinateMap U) z))
        hVal).trans hComp.symm)
    have haDiff := ((hα i).contDiffAt ((hOpen i).mem_nhds hz)).differentiableAt (by simp)
    have hbDiff := ((hB i).contDiffAt ((hOpen i).mem_nhds hz)).differentiableAt (by simp)
    rw [hEq, extDeriv_add haDiff (hbDiff.const_smul (-1 : ℝ)), extDeriv_smul, ha, hβEq]
    simp
  have hZero (y : F) (hy : y ∈ V) (v : F) : θ (s o) (c (s o) o, y) (0, v) = 0 := by
    let x := c (s o) o
    let D := (ContinuousLinearMap.id ℝ E).prodMap ((fderiv ℂ U y).restrictScalars ℝ)
    have hD : fderiv ℝ (productRightCoordinateMap U) (x, y) = D :=
      (productRightCoordinateMap_hasFDerivAt (hd j k y hy)).fderiv
    change ofSubsingleton ℝ (E × F) ℝ (0 : Fin 1) (θ (s o) (x, y)) (fun _ => (0, v)) = 0
    rw [hAlt]
    change α.form (s o) (x, y) (fun _ => (0, v)) -
      (β.form (s o) (x, U y)).compContinuousLinearMap (fderiv ℝ (productRightCoordinateMap U) (x, y))
        (fun _ => (0, v)) = 0
    rw [hD, α.zero_on_fiber y hy.1]
    change 0 - β.form (s o) (x, U y) (fun _ => (0, (fderiv ℂ U y) v)) = 0
    have hUy : U y ∈ (d k).target := (d k).map_source hy.2
    have hB₀ := β.zero_on_fiber (U y) hUy ((fderiv ℂ U y) v)
    rw [hB₀, sub_self]
  obtain ⟨g, hg₀, hg, hgD⟩ :=
    exists_productChartOneFormPotential c s hs hc U.open_source θ hθ hCompat hClosed o hZero
  refine ⟨g, hg₀, hg, fun i z hz => ?_⟩
  rw [(hgD i z hz).fderiv]
  exact hAlt i z

end

end Uniruledness.AbelianCover
