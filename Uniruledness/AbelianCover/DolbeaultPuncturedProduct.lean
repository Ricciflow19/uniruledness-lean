import Uniruledness.AbelianCover.BoundedToricLaurentApproximation
import Uniruledness.AbelianCover.ComplexCauchyRiemann
import Uniruledness.AbelianCover.DolbeaultCoordinateProductSolution

/-!
# Global first Dolbeault potentials on the toric coordinate opens
-/

namespace Uniruledness.AbelianCover

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev domain (l R : Fin 3 → ℝ) := boundedAnnularCoordinates Finset.univ l R
private abbrev Radius (k : ℕ) : ℝ := (k : ℝ) + 2
private def lower (J : Finset (Fin 3)) (k : ℕ) (i : Fin 3) : ℝ :=
  if i ∈ J then (Radius k)⁻¹ else -1
private abbrev Box (J : Finset (Fin 3)) (k : ℕ) := domain (lower J k) (fun _ => Radius k)

private theorem box_isOpen (J : Finset (Fin 3)) (k : ℕ) : IsOpen (Box J k) :=
  boundedAnnularCoordinates_isOpen _ _ _

private theorem radius_pos (k : ℕ) : 0 < Radius k := by dsimp [Radius]; positivity

private theorem radius_mono : Monotone Radius := by
  intro n m h
  dsimp [Radius]
  linarith [show (n : ℝ) ≤ (m : ℝ) from Nat.cast_le.mpr h]

private theorem radius_lt_succ (k : ℕ) : Radius k < Radius (k + 1) := by
  dsimp [Radius]
  push_cast
  linarith

private theorem lower_mono_reverse (J : Finset (Fin 3)) {n m : ℕ} (h : n ≤ m) (i : Fin 3) :
    lower J m i ≤ lower J n i := by
  by_cases hi : i ∈ J
  · simp only [lower, ite_eq_left hi]
    exact (inv_le_inv₀ (radius_pos m) (radius_pos n)).mpr (radius_mono h)
  · simp [lower, hi]

private theorem box_mono (J : Finset (Fin 3)) : Monotone (Box J) :=
  fun _ _ h _ hx i hi => complexOpenAnnulus_mono (lower_mono_reverse J h i) (radius_mono h) (hx i hi)

private theorem box_subset_punctured (J : Finset (Fin 3)) (k : ℕ) :
    Box J k ⊆ puncturedCoordinates J := by
  intro x hx i hi
  have h : (Radius k)⁻¹ < ‖x i‖ := by simpa [lower, hi] using (hx i (Finset.mem_univ i)).1
  exact norm_pos_iff.mp ((inv_pos.mpr (radius_pos k)).trans h)

private theorem exists_mem_box {J : Finset (Fin 3)} {x : V} (hx : x ∈ puncturedCoordinates J) :
    ∃ k, x ∈ Box J k := by
  classical
  let A (i : Fin 3) := max ‖x i‖ (‖x i‖⁻¹)
  let m := ∑ i, A i
  obtain ⟨k, hk⟩ := exists_nat_gt m
  have hA (i : Fin 3) : A i < Radius k := by
    have hm : A i ≤ m := Finset.single_le_sum (fun i _ => le_trans (norm_nonneg (x i)) (le_max_left _ _)) (Finset.mem_univ i)
    dsimp [Radius]
    linarith [hm]
  refine ⟨k, fun i _ => ⟨?_, (le_max_left _ _).trans_lt (hA i)⟩⟩
  by_cases hi : i ∈ J
  · have hn := norm_pos_iff.mpr (hx i hi)
    have hh := (le_max_right ‖x i‖ (‖x i‖⁻¹)).trans_lt (hA i)
    simp only [lower, ite_eq_left hi]
    simpa only [inv_inv] using (inv_lt_inv₀ (radius_pos k) (inv_pos.mpr hn)).mpr hh
  · simp only [lower, ite_eq_right hi]
    linarith [norm_nonneg (x i)]

private theorem annularProduct_eq_domain (l R : Fin 3 → ℝ) :
    complexCoordinateProduct (fun j => complexOpenAnnulus (l j) (R j)) = domain l R := by
  ext
  simp [complexCoordinateProduct, boundedAnnularCoordinates]

private theorem cutoff_box {J : Finset (Fin 3)} (k : ℕ) (i : Fin 3) :
    Nonempty (PlaneCoordinateCutoff (complexOpenAnnulus (lower J k i) (Radius k))
      (complexOpenAnnulus (lower J (k + 1) i) (Radius (k + 1)))) := by
  by_cases hi : i ∈ J
  · have hpos := radius_pos k
    have hl : (Radius (k + 1))⁻¹ < (Radius k)⁻¹ :=
      (inv_lt_inv₀ (radius_pos (k + 1)) hpos).mpr (radius_lt_succ k)
    have hk : (1 : ℝ) < Radius k := by dsimp [Radius]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hIn : (Radius k)⁻¹ < Radius k := (inv_lt_one_of_one_lt₀ hk).trans hk
    simpa only [lower, ite_eq_left hi] using
      (show Nonempty (PlaneCoordinateCutoff (complexOpenAnnulus (Radius k)⁻¹ (Radius k))
        (complexOpenAnnulus (Radius (k + 1))⁻¹ (Radius (k + 1)))) from
          ⟨planeCoordinateCutoff_annulus (inv_nonneg.mpr (radius_pos (k + 1)).le) hl hIn (radius_lt_succ k)⟩)
  · have he (r : ℝ) : complexOpenAnnulus (-1) r = ball (0 : ℂ) r := by
      ext z
      rw [mem_ball_zero_iff]
      exact ⟨fun h => h.2, fun h => ⟨by linarith [norm_nonneg z], h⟩⟩
    simpa only [lower, ite_eq_right hi, he] using
      (show Nonempty (PlaneCoordinateCutoff (ball (0 : ℂ) (Radius k)) (ball 0 (Radius (k + 1)))) from
        ⟨planeCoordinateCutoff_ball (radius_pos k) (radius_lt_succ k)⟩)

set_option maxHeartbeats 7900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_potential_on_box {J : Finset (Fin 3)} (k : ℕ)
    (a : SmoothDolbeaultOneData (puncturedCoordinates J)) :
    ∃ u : V → ℂ, ContDiffOn ℝ ∞ u (Box J k) ∧
      ∀ x ∈ Box J k, ∀ v, antiHolomorphicFunctionDifferential u v x = a.coeff x v := by
  let U (i : Fin 3) := complexOpenAnnulus (lower J k i) (Radius k)
  let W (i : Fin 3) := complexOpenAnnulus (lower J (k + 1) i) (Radius (k + 1))
  let s := (univ : Set V)
  let L := ContinuousLinearMap.snd ℂ V V
  have hU : complexCoordinateProduct U = Box J k := annularProduct_eq_domain _ _
  have hW : complexCoordinateProduct W = Box J (k + 1) := annularProduct_eq_domain _ _
  have hMap : MapsTo L (s ×ˢ complexCoordinateProduct W) (puncturedCoordinates J) :=
    fun q hq => box_subset_punctured J (k + 1) (hW ▸ hq.2)
  let a' := a.pullbackLinear (isOpen_puncturedCoordinates J) L hMap
  let cutoff (i : Fin 3) : PlaneCoordinateCutoff (U i) (W i) := Classical.choice (cutoff_box k i)
  obtain ⟨g, hg, hgEq, _⟩ := exists_dolbeaultSolutionOnCoordinateProduct 3 isOpen_univ
    (fun i => complexOpenAnnulus_isOpen _ _) (fun i => complexOpenAnnulus_isOpen _ _)
    (fun i => complexOpenAnnulus_mono (lower_mono_reverse J (Nat.le_succ k) i) (radius_lt_succ k).le)
    cutoff a'
  let u (z : V) := g (0, z)
  have hg' : ContDiffOn ℝ ∞ g (s ×ˢ Box J k) := hU ▸ hg
  have hu : ContDiffOn ℝ ∞ u (Box J k) :=
    hg'.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz => ⟨mem_univ _, hz⟩)
  refine ⟨u, hu, ?_⟩
  intro z hz v
  have hPoint : ((0 : V), z) ∈ s ×ˢ Box J k := ⟨mem_univ _, hz⟩
  have hD := (hg'.contDiffAt ((isOpen_univ.prod (box_isOpen J k)).mem_nhds hPoint)).differentiableAt (by simp)
  have ht := antiHolomorphicFunctionDifferential_comp_clm (ContinuousLinearMap.inr ℂ V V) hD v
  change antiHolomorphicFunctionDifferential u v z =
    antiHolomorphicFunctionDifferential g (0, v) (0, z) at ht
  rw [ht, hgEq _ ⟨mem_univ _, hU.symm ▸ hz⟩, SmoothDolbeaultOneData.pullbackLinear_apply]
  rfl

private theorem sum_range_differences {E : Type*} [AddCommGroup E] (u p : ℕ → E) (N : ℕ) :
    u 0 + (∑ j ∈ Finset.range N, (u (j + 1) - u j - p j)) =
      u N - ∑ j ∈ Finset.range N, p j := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, ih]
      abel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 3072 in
set_option backward.isDefEq.respectTransparency false in
/-- Every smooth closed Dolbeault one-form on a product of three
filled or punctured complex planes has a global smooth potential. -/
theorem exists_dolbeaultPotential_puncturedProduct (J : Finset (Fin 3))
    (a : SmoothDolbeaultOneData (puncturedCoordinates J)) :
    ∃ u : V → ℂ, ContDiffOn ℝ ∞ u (puncturedCoordinates J) ∧
      ∀ x ∈ puncturedCoordinates J, ∀ v, antiHolomorphicFunctionDifferential u v x = a.coeff x v := by
  classical
  choose w hw hSol using fun k => exists_potential_on_box (k + 1) a
  let d (k : ℕ) : V → ℂ := w (k + 1) - w k
  have hd (k : ℕ) : DifferentiableOn ℂ (d k) (Box J (k + 1)) := by
    intro x hx
    have hx' := box_mono J (Nat.le_succ (k + 1)) hx
    have h₁ := ((hw (k + 1)).contDiffAt ((box_isOpen J (k + 2)).mem_nhds hx')).differentiableAt (by simp)
    have h₀ := ((hw k).contDiffAt ((box_isOpen J (k + 1)).mem_nhds hx)).differentiableAt (by simp)
    apply (differentiableAt_complex_of_antiHolomorphicFunctionDifferential_eq_zero (h₁.sub h₀) ?_).differentiableWithinAt
    intro v
    change antiHolomorphicFunctionDifferential (fun y => w (k + 1) y - w k y) v x = 0
    rw [antiHolomorphicFunctionDifferential_sub h₁ h₀, hSol (k + 1) x hx' v, hSol k x hx v, sub_self]
  let ε (k : ℕ) := (1 / 2 : ℝ) ^ k
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hεSum : Summable ε := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hApprox (k : ℕ) :
      ∃ p : V → ℂ, DifferentiableOn ℂ p (puncturedCoordinates J) ∧
        ∀ x ∈ Box J k, ‖d k x - p x‖ < ε k := by
    have hL (i : Fin 3) : lower J (k + 1) i < (Radius k)⁻¹ := by
      by_cases hi : i ∈ J
      · simpa only [lower, ite_eq_left hi] using
          (inv_lt_inv₀ (radius_pos (k + 1)) (radius_pos k)).mpr (radius_lt_succ k)
      · simp only [lower, ite_eq_right hi]
        linarith [inv_pos.mpr (radius_pos k)]
    have hk : (1 : ℝ) < Radius k := by dsimp [Radius]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hInv : (Radius k)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hk
    have hRadius : InteriorPolyradius (lower J (k + 1)) (fun _ => Radius (k + 1)) (fun _ => Radius k) :=
      fun i => ⟨radius_pos k, (hL i).trans (hInv.trans hk), radius_lt_succ k⟩
    have hInner : InteriorPolyradius (lower J (k + 1)) (fun _ => Radius (k + 1)) (fun _ => (Radius k)⁻¹) :=
      fun i => ⟨inv_pos.mpr (radius_pos k), hL i, hInv.trans (hk.trans (radius_lt_succ k))⟩
    have hT : InteriorPolyradius (lower J (k + 1)) (fun _ => Radius (k + 1)) (fun _ => 1) :=
      fun i => ⟨zero_lt_one, (hL i).trans hInv, hk.trans (radius_lt_succ k)⟩
    have hJ : annularPuncturedIndices (lower J (k + 1)) = J := by
      ext i
      by_cases hi : i ∈ J
      · simp [annularPuncturedIndices, lower, hi, inv_nonneg.mpr (radius_pos _).le]
      · simp [annularPuncturedIndices, lower, hi]
    have hBox : shrinkAnnularLower (lower J (k + 1)) (fun _ => (Radius k)⁻¹) = lower J k := by
      funext i
      by_cases hi : i ∈ J
      · simp [shrinkAnnularLower, lower, hi, not_lt.mpr (inv_nonneg.mpr (radius_pos (k + 1)).le)]
      · simp [shrinkAnnularLower, lower, hi]
    obtain ⟨p, hp, hBound⟩ := exists_laurent_approximation_on_inner_product (hd k) hT hInner hRadius (hε k)
    rw [hBox] at hBound
    exact ⟨p, hJ ▸ hp, hBound⟩
  choose p hp hBound using hApprox
  let e (k : ℕ) := d k - p k
  have hSmall {N j : ℕ} {x : V} (hx : x ∈ Box J N) :
      ‖e (j + N) x‖ ≤ ε (j + N) := (hBound (j + N) x (box_mono J (Nat.le_add_left N j) hx)).le
  have hTailSummable (N : ℕ) (x : V) (hx : x ∈ Box J N) :
      Summable (fun j => e (j + N) x) := by
    apply Summable.of_norm
    exact ((summable_nat_add_iff N).mpr hεSum).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun _ => hSmall hx)
  let u (x : V) := w 0 x + ∑' k, e k x
  have hLoc (N : ℕ) :
      DifferentiableOn ℂ (fun x => ∑' j, e (j + N) x) (Box J N) := by
    apply differentiableOn_tsum_of_local_norm_bound (box_isOpen J N)
    · intro j
      exact ((hd (j + N)).mono (box_mono J (Nat.le_succ_of_le (Nat.le_add_left N j)))).sub
        ((hp (j + N)).mono (box_subset_punctured J N))
    · intro x hx
      obtain ⟨ρ, hρ, hρSub⟩ := Metric.isOpen_iff.mp (box_isOpen J N) x hx
      exact ⟨ρ, hρ, hρSub, fun j => ε (j + N), (summable_nat_add_iff N).mpr hεSum,
        fun _ _ hy => hSmall (hρSub hy)⟩
  have hAt (x : V) (hx : x ∈ puncturedCoordinates J) :
      ContDiffAt ℝ ∞ u x ∧ ∀ v, antiHolomorphicFunctionDifferential u v x = a.coeff x v := by
    obtain ⟨N, hxN⟩ := exists_mem_box hx
    let B := Box J N
    let F (y : V) := w N y - ∑ j ∈ Finset.range N, p j y + ∑' j, e (j + N) y
    have hEq : EqOn u F B := by
      intro y hy
      have hs : Summable (fun j => e j y) :=
        (summable_nat_add_iff (f := fun j => e j y) N).mp (hTailSummable N y hy)
      change w 0 y + (∑' j, e j y) = F y
      rw [← hs.sum_add_tsum_nat_add N, ← add_assoc]
      exact congrArg (fun z => z + ∑' j, e (j + N) y)
        (sum_range_differences (fun k => w k y) (fun k => p k y) N)
    have hNear : u =ᶠ[𝓝 x] F := ((box_isOpen J N).eventually_mem hxN).mono hEq
    have hSub : B ⊆ Box J (N + 1) := box_mono J (Nat.le_succ _)
    have hWLoc := (hw N).contDiffAt ((box_isOpen J (N + 1)).mem_nhds (hSub hxN))
    have hPoly : DifferentiableOn ℂ (fun y => ∑ j ∈ Finset.range N, p j y) B :=
      DifferentiableOn.fun_sum (fun j _ => (hp j).mono (box_subset_punctured J N))
    have hRest : DifferentiableOn ℂ
        (fun y => -(∑ j ∈ Finset.range N, p j y) + ∑' j, e (j + N) y) B :=
      hPoly.neg.add (hLoc N)
    have hRestSmooth := (contDiffOn_real_of_complexDifferentiableOn (box_isOpen J N) hRest).contDiffAt
      ((box_isOpen J N).mem_nhds hxN)
    have hF : F = w N + (fun y => -(∑ j ∈ Finset.range N, p j y) + ∑' j, e (j + N) y) := by
      funext y
      simp only [F, Pi.add_apply, sub_eq_add_neg, add_assoc]
    have hFSmooth : ContDiffAt ℝ ∞ F x := by
      rw [hF]
      exact hWLoc.add hRestSmooth
    refine ⟨hFSmooth.congr_of_eventuallyEq hNear, ?_⟩
    intro v
    have hDiffEq : antiHolomorphicFunctionDifferential u v x =
        antiHolomorphicFunctionDifferential F v x := by
      unfold antiHolomorphicFunctionDifferential
      rw [hNear.fderiv_eq]
    rw [hDiffEq]
    have hS := (hRest x hxN).differentiableAt ((box_isOpen J N).mem_nhds hxN)
    rw [hF, antiHolomorphicFunctionDifferential_add (hWLoc.differentiableAt (by simp))
      (hS.restrictScalars ℝ), antiHolomorphicFunctionDifferential_eq_zero_of_differentiableAt hS,
      add_zero, hSol N x (hSub hxN)]
  exact ⟨u, fun x hx => (hAt x hx).1.contDiffWithinAt, fun x hx => (hAt x hx).2⟩

end

end Uniruledness.AbelianCover
