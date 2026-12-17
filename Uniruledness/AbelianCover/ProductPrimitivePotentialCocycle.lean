import Uniruledness.AbelianCover.ProductLocalPrimitiveOverlap

/-!
# The Čech cocycle of normalized overlap potentials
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

variable {c : I → OpenPartialHomeomorph M E} {d : J → OpenPartialHomeomorph N F}

local notation "L" => ContinuousLinearMap.inl ℝ E F

variable {s : M → I} {o : M}
  {η : closedChartTwoForms (holomorphicProductCharts c d) (A (holomorphicProductCharts c d))}

omit [CompleteSpace E] [CompleteSpace F] in
/-- Potentials of all differences of local primitives, normalized on the
same vertical fiber and expressed in the first of the two vertical charts. -/
structure NormalizedProductOverlapPotentials
    (α : ∀ j, NormalizedProductLocalPrimitive c d η j (s o) (c (s o) o)) where
  potential : J → J → M × F → ℝ
  normalized : ∀ j k y, potential j k (o, y) = 0
  smooth : ∀ j k i, ContDiffOn ℝ ∞ (fun z : E × F => potential j k ((c i).symm z.1, z.2))
    ((c i).target ×ˢ ((d j).symm.trans (d k)).source)
  differential : ∀ j k i z, z ∈ (c i).target ×ˢ ((d j).symm.trans (d k)).source →
    ofSubsingleton ℝ (E × F) ℝ (0 : Fin 1)
      (fderiv ℝ (fun w : E × F => potential j k ((c i).symm w.1, w.2)) z) =
      (α j).form i z - productRightCoordinateFormPullback ((d j).symm.trans (d k)) ((α k).form i) z

set_option backward.isDefEq.respectTransparency false in
/-- Each pair of local primitives admits a normalized, smooth overlap potential. -/
theorem exists_normalizedProductOverlapPotentials [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    (hs : ∀ p, p ∈ (c (s p)).source)
    (hc : ∀ i k u, u ∈ ((c i).symm.trans (c k)).source → AnalyticAt ℂ ((c i).symm.trans (c k)) u)
    (hd : ∀ j k u, u ∈ ((d j).symm.trans (d k)).source → AnalyticAt ℂ ((d j).symm.trans (d k)) u)
    (α : ∀ j, NormalizedProductLocalPrimitive c d η j (s o) (c (s o) o)) :
    Nonempty (NormalizedProductOverlapPotentials α) := by
  choose g h₀ hS hD using
    fun j k => exists_productLocalPrimitive_overlapPotential s hs hc hd o (α j) (α k)
  exact ⟨⟨g, h₀, hS, hD⟩⟩

variable {α : ∀ j, NormalizedProductLocalPrimitive c d η j (s o) (c (s o) o)}
  (g : NormalizedProductOverlapPotentials α)
  (hd : ∀ j k u, u ∈ ((d j).symm.trans (d k)).source → AnalyticAt ℂ ((d j).symm.trans (d k)) u)

private def horizontalValue (i : I) (j : J) (x : E) (y : F) : E →L[ℝ] ℝ :=
  let C := (ofSubsingletonLIE (𝕜 := ℝ) (E := E × F) (F := ℝ) (0 : Fin 1)).symm
  (C ((α j).form i (x, y))).comp L

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
include hd in
private theorem NormalizedProductOverlapPotentials.hasFDerivAt_horizontal
    (i : I) (j k : J) {x : E} (hx : x ∈ (c i).target)
    (q : N) (hjq : q ∈ (d j).source) (hkq : q ∈ (d k).source) :
    HasFDerivAt (fun w => g.potential j k ((c i).symm w, d j q))
      (horizontalValue (α := α) i j x (d j q) - horizontalValue (α := α) i k x (d k q)) x := by
  let y := d j q
  let U := (d j).symm.trans (d k)
  let G (z : E × F) := g.potential j k ((c i).symm z.1, z.2)
  have hy : y ∈ U.source := ⟨(d j).map_source hjq, by
    change (d j).symm (d j q) ∈ (d k).source
    rwa [(d j).left_inv hjq]⟩
  have hUy : U y = d k q := congrArg (d k) ((d j).left_inv hjq)
  have hG : ContDiffAt ℝ ∞ G (x, y) :=
    (g.smooth j k i).contDiffAt (((c i).open_target.prod U.open_source).mem_nhds
      (show (x, y) ∈ (c i).target ×ˢ U.source from ⟨hx, hy⟩))
  have hD : HasFDerivAt (fun w => G (w, y)) ((fderiv ℝ G (x, y)).comp L) x := by
    exact (hG.differentiableAt (by simp)).hasFDerivAt.comp x (coordinateHorizontalInsert_hasFDerivAt x y)
  have hEq : (fderiv ℝ G (x, y)).comp L =
      horizontalValue (α := α) i j x y - horizontalValue (α := α) i k x (d k q) := by
    apply ContinuousLinearMap.ext
    intro u
    have hDiff := congrArg (fun θ : (E × F) [⋀^Fin 1]→L[ℝ] ℝ => θ (fun _ => (u, 0)))
      (g.differential j k i (x, y) ⟨hx, hy⟩)
    let D := (ContinuousLinearMap.id ℝ E).prodMap ((fderiv ℂ U y).restrictScalars ℝ)
    have hDeriv : fderiv ℝ (productRightCoordinateMap U) (x, y) = D :=
      (productRightCoordinateMap_hasFDerivAt (hd j k y hy)).fderiv
    change fderiv ℝ G (x, y) (u, 0) = (α j).form i (x, y) (fun _ => (u, 0)) -
      ((α k).form i (x, U y)).compContinuousLinearMap (fderiv ℝ (productRightCoordinateMap U) (x, y))
        (fun _ => (u, 0)) at hDiff
    rw [hDeriv, hUy] at hDiff
    have hVec : D (u, 0) = (u, 0) := by simp [D, ContinuousLinearMap.coe_prodMap']
    simp only [compContinuousLinearMap_apply, Function.comp_def, hVec] at hDiff
    exact hDiff
  rw [hEq] at hD
  exact hD

set_option maxHeartbeats 12500000 in
set_option backward.isDefEq.respectTransparency false in
include hd in
/-- Normalized overlap potentials obey the Čech cocycle identity on
every triple overlap. -/
theorem normalizedProductOverlapPotential_cocycle [PreconnectedSpace M]
    (hs : ∀ p, p ∈ (c (s p)).source) (j k l : J) (p : M) (q : N)
    (hj : q ∈ (d j).source) (hk : q ∈ (d k).source) (hl : q ∈ (d l).source) :
    g.potential j k (p, d j q) + g.potential k l (p, d k q) = g.potential j l (p, d j q) := by
  let f (p : M) := g.potential j k (p, d j q) + g.potential k l (p, d k q) - g.potential j l (p, d j q)
  have hLoc : IsLocallyConstant f := isLocallyConstant_of_chart_fderiv_eq_zero c s hs f fun i x hx => by
    have h₁ := g.hasFDerivAt_horizontal hd i j k hx q hj hk
    have h₂ := g.hasFDerivAt_horizontal hd i k l hx q hk hl
    have h₃ := g.hasFDerivAt_horizontal hd i j l hx q hj hl
    have hD := (h₁.add h₂).sub h₃
    have hZero : (horizontalValue (α := α) i j x (d j q) - horizontalValue (α := α) i k x (d k q)) +
        (horizontalValue (α := α) i k x (d k q) - horizontalValue (α := α) i l x (d l q)) -
        (horizontalValue (α := α) i j x (d j q) - horizontalValue (α := α) i l x (d l q)) = 0 := by abel
    rw [hZero] at hD
    exact ⟨hD.differentiableAt, hD.fderiv⟩
  have hBase : f o = 0 := by simp only [f, g.normalized, add_zero, sub_self]
  exact sub_eq_zero.mp ((hLoc.apply_eq_of_preconnectedSpace p o).trans hBase)

end

end Uniruledness.AbelianCover
