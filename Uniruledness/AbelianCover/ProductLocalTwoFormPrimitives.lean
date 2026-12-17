import Uniruledness.AbelianCover.ProductVerticalChartPrimitives

/-!
# Normalized local primitives for closed two-forms on products
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap Set MeasureTheory
open scoped ContDiff Topology

noncomputable section

variable {M N E F I J : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

variable {c : I → OpenPartialHomeomorph M E} {d : J → OpenPartialHomeomorph N F}

private abbrev A {X V L : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (k : L → OpenPartialHomeomorph X V) :=
  fun i j x => fderiv ℂ ((k i).symm.trans (k j)) x

local notation "P" => holomorphicProductCharts c d
local notation "L" => ContinuousLinearMap.inl ℝ E F
local notation "S" => ContinuousLinearMap.fst ℝ E F

set_option maxHeartbeats 20000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Over a convex right coordinate domain, a closed two-form with an
exact horizontal slice has a compatible primitive. The primitive has zero
vertical component along the distinguished vertical fiber if the two-form
has zero restriction to that fiber. -/
theorem exists_productLocalTwoFormPrimitive
    (hc : ∀ i k u, u ∈ ((c i).symm.trans (c k)).source → AnalyticAt ℂ ((c i).symm.trans (c k)) u)
    (hd : ∀ j l u, u ∈ ((d j).symm.trans (d l)).source → AnalyticAt ℂ ((d j).symm.trans (d l)) u)
    (η : closedChartTwoForms P (A P)) (j : J) {T : Set F} {b : F}
    (hSub : T ⊆ (d j).target) (hT : IsOpen T) (hConv : Convex ℝ T) (hb : b ∈ T)
    (ξ : smoothCompatibleChartForms c (A c) 1)
    (hSlice : ∀ i x, x ∈ (c i).target →
      (η.val (i, j) (x, b)).compContinuousLinearMap L = extDeriv (ξ.val i) x)
    (i₀ : I) (x₀ : E) (hx₀ : x₀ ∈ (c i₀).target)
    (hFiber : ∀ y ∈ T, ∀ u v : F, η.val (i₀, j) (x₀, y) ![(0, u), (0, v)] = 0) :
    ∃ θ : I → E × F → (E × F) [⋀^Fin 1]→L[ℝ] ℝ,
      (∀ i, ContDiffOn ℝ ∞ (θ i) ((c i).target ×ˢ T)) ∧
      (∀ i k x, x ∈ ((c i).symm.trans (c k)).source → ∀ y ∈ T,
        let U := (c i).symm.trans (c k)
        θ i (x, y) = (θ k (U x, y)).compContinuousLinearMap
          (((fderiv ℂ U x).restrictScalars ℝ).prodMap (ContinuousLinearMap.id ℝ F))) ∧
      (∀ i z, z ∈ (c i).target ×ˢ T → extDeriv (θ i) z = η.val (i, j) z) ∧
      ∀ y ∈ T, ∀ v : F, θ i₀ (x₀, y) (fun _ => (0, v)) = 0 := by
  let R (i : I) (z : E × F) := coordinateVerticalTwoFormPrimitive b (η.val (i, j)) z
  let B (i : I) (z : E × F) := ofSubsingleton ℝ (E × F) ℝ (0 : Fin 1) (R i z)
  let Z (i : I) (z : E × F) := (ξ.val i z.1).compContinuousLinearMap S
  let C := (ofSubsingletonLIE (𝕜 := ℝ) (E := E × F) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  let D : (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ((E × F) [⋀^Fin 1]→L[ℝ] ℝ) := compContinuousLinearMapCLM S
  have hη (i : I) : ContDiffOn ℝ ∞ (η.val (i, j)) ((c i).target ×ˢ T) :=
    (smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible η) (i, j)).mono
      (show (c i).target ×ˢ T ⊆ (P (i, j)).target from fun _ hz => ⟨hz.1, hSub hz.2⟩)
  have hOpen (i : I) : IsOpen ((c i).target ×ˢ T) := (c i).open_target.prod hT
  have hB (i : I) : ContDiffOn ℝ ∞ (B i) ((c i).target ×ˢ T) :=
    C.contDiff.comp_contDiffOn (coordinateVerticalTwoFormPrimitive_contDiffOn
      (c i).open_target hT hConv hb (hη i))
  have hZ (i : I) : ContDiffOn ℝ ∞ (Z i) ((c i).target ×ˢ T) :=
    D.contDiff.comp_contDiffOn ((smoothCompatibleChartForms_smooth ξ.property i).comp
      contDiffOn_fst (fun _ hz => hz.1))
  refine ⟨fun i => B i + Z i, fun i => (hB i).add (hZ i), ?_, ?_, ?_⟩
  · intro i k x hx y hy
    let U := (c i).symm.trans (c k)
    let f := (fderiv ℂ U x).restrictScalars ℝ
    let H := f.prodMap (ContinuousLinearMap.id ℝ F)
    have hR := productVerticalPrimitive_changeHorizontal hc hd η i k j hSub hConv hb hy hx
    change R i (x, y) = (R k (U x, y)).comp H at hR
    have hξ : ξ.val i x = (ξ.val k (U x)).compContinuousLinearMap f :=
      smoothCompatibleChartForms_pullback ξ.property i k x hx
    change B i (x, y) + Z i (x, y) =
      (B k (U x, y) + Z k (U x, y)).compContinuousLinearMap H
    rw [show (B k (U x, y) + Z k (U x, y)).compContinuousLinearMap H =
      (B k (U x, y)).compContinuousLinearMap H + (Z k (U x, y)).compContinuousLinearMap H from
        (compContinuousLinearMapₗ H).map_add _ _]
    congr 1
    · apply ContinuousAlternatingMap.ext
      intro v
      change R i (x, y) (v 0) = R k (U x, y) (H (v 0))
      rw [hR]
      rfl
    · change (ξ.val i x).compContinuousLinearMap S =
        ((ξ.val k (U x)).compContinuousLinearMap S).compContinuousLinearMap H
      rw [hξ]
      rfl
  · intro i z hz
    have hDiffB := ((hB i).contDiffAt ((hOpen i).mem_nhds hz)).differentiableAt (by simp)
    have hDiffZ := ((hZ i).contDiffAt ((hOpen i).mem_nhds hz)).differentiableAt (by simp)
    rw [extDeriv_add hDiffB hDiffZ]
    have hRB := extDeriv_coordinateVerticalTwoFormPrimitive_eqOn (c i).open_target hT hConv hb
      ((hη i).of_le (by simp)) (fun w hw => closedChartTwoForms_closed η (i, j) w ⟨hw.1, hSub hw.2⟩) hz
    change extDeriv (B i) z = η.val (i, j) z -
      (η.val (i, j) (z.1, b)).compContinuousLinearMap coordinateHorizontalProjection at hRB
    have hξD := ((smoothCompatibleChartForms_smooth ξ.property i).contDiffAt
      ((c i).open_target.mem_nhds hz.1)).differentiableAt (by simp)
    have hS : ContDiffAt ℝ 2 (Prod.fst : E × F → E) z :=
      (ContinuousLinearMap.fst ℝ E F).contDiff.contDiffAt
    have hDZ := extDeriv_pullback (f := (Prod.fst : E × F → E)) hξD hS (by simp)
    have hD (w : E × F) : fderiv ℝ (Prod.fst : E × F → E) w = S :=
      (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.fderiv
    simp only [hD] at hDZ
    change extDeriv (Z i) z = (extDeriv (ξ.val i) z.1).compContinuousLinearMap S at hDZ
    rw [hRB, hDZ, ← hSlice i z.1 hz.1]
    change η.val (i, j) z - (η.val (i, j) (z.1, b)).compContinuousLinearMap coordinateHorizontalProjection +
      (η.val (i, j) (z.1, b)).compContinuousLinearMap coordinateHorizontalProjection = _
    exact sub_add_cancel _ _
  · intro y hy v
    change R i₀ (x₀, y) (0, v) + ξ.val i₀ x₀ (fun _ => 0) = 0
    rw [coordinateVerticalTwoFormPrimitive_apply hConv hb ((hη i₀).of_le (by simp)) ⟨hx₀, hy⟩]
    have hInt : (∫ t in (0 : ℝ)..1,
        η.val (i₀, j) (x₀, b + t • (y - b)) ![(0, y - b), (0, t • v)]) = 0 := by
      calc
        _ = ∫ _t in (0 : ℝ)..1, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
          exact hFiber _ (hConv.add_smul_sub_mem hb hy ht') _ _
        _ = 0 := intervalIntegral.integral_zero
    change (∫ t in (0 : ℝ)..1,
      η.val (i₀, j) (x₀, b + t • (y - b)) ![(0, y - b), (0, t • v)]) + ξ.val i₀ x₀ (fun _ => 0) = 0
    rw [hInt]
    rw [zero_add]
    exact (ξ.val i₀ x₀).map_coord_zero (0 : Fin 1) rfl

end

end Uniruledness.AbelianCover
