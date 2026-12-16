import Uniruledness.AbelianCover.AffinePerturbationCollision
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The equation for a directional derivative to vanish is regular for
affine perturbations with an immersed input coordinate map. -/

namespace Uniruledness.AbelianCover

open ContinuousLinearMap Function
open scoped ContDiff

noncomputable section

variable {V E D X : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "P" => (V × ℝ) →L[ℝ] E

/-- The chain-rule expression for a directional derivative of an
affinely perturbed map after smooth postcomposition. -/
def affinePerturbedDirection
    (h : X → E) (s : X → V) (g : E → D) (z : P × (X × X)) : D :=
  fderiv ℝ g (affinePerturbedValue h s z.1 z.2.1)
    (fderiv ℝ h z.2.1 z.2.2 + z.1 (fderiv ℝ s z.2.1 z.2.2, 0))

theorem fderiv_affinePerturbedValue_direction
    {h : X → E} {s : X → V} {g : E → D} {x v : X} {A : P}
    (hh : DifferentiableAt ℝ h x) (hs : DifferentiableAt ℝ s x)
    (hg : DifferentiableAt ℝ g (affinePerturbedValue h s A x)) :
    fderiv ℝ (fun y => g (affinePerturbedValue h s A y)) x v =
      affinePerturbedDirection h s g (A, x, v) := by
  have hPair := hs.hasFDerivAt.prodMk (hasFDerivAt_const (1 : ℝ) x)
  have hSum := hh.hasFDerivAt.add (A.hasFDerivAt.comp x hPair)
  exact DFunLike.congr_fun (hg.hasFDerivAt.comp x hSum).fderiv v


section LinearFeature

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "P'" => W →L[ℝ] E

/-- The directional derivative of a linearly perturbed feature
map after smooth postcomposition. -/
def linearFeaturePerturbedDirection
    (h : X → E) (s : X → W) (g : E → D) (z : P' × (X × X)) : D :=
  fderiv ℝ g (linearFeaturePerturbedValue h s z.1 z.2.1)
    (fderiv ℝ h z.2.1 z.2.2 + z.1 (fderiv ℝ s z.2.1 z.2.2))

theorem fderiv_linearFeaturePerturbedValue_direction
    {h : X → E} {s : X → W} {g : E → D} {x v : X} {A : P'}
    (hh : DifferentiableAt ℝ h x) (hs : DifferentiableAt ℝ s x)
    (hg : DifferentiableAt ℝ g (linearFeaturePerturbedValue h s A x)) :
    fderiv ℝ (fun y => g (linearFeaturePerturbedValue h s A y)) x v =
      linearFeaturePerturbedDirection h s g (A, x, v) := by
  have hSum := hh.hasFDerivAt.add (A.hasFDerivAt.comp x hs.hasFDerivAt)
  exact DFunLike.congr_fun (hg.hasFDerivAt.comp x hSum).fderiv v

set_option maxHeartbeats 3500000 in
/-- Independent variation of the first derivative while
fixing the feature value makes the vanishing-direction equation regular. -/
theorem linearFeaturePerturbation_direction_regular
    {h : X → E} {s : X → W} {g : E → D} {A : P'} {x v : X}
    (hh : ContDiffAt ℝ ∞ h x) (hs : ContDiffAt ℝ ∞ s x)
    (hg : ContDiffAt ℝ ∞ g (linearFeaturePerturbedValue h s A x))
    (hSep : ∀ w : E, ∃ B : P', B (s x) = 0 ∧ B (fderiv ℝ s x v) = w)
    (hOnto : Surjective (fderiv ℝ g (linearFeaturePerturbedValue h s A x))) :
    ∃ L : (P' × (X × X)) →L[ℝ] D,
      HasStrictFDerivAt (linearFeaturePerturbedDirection h s g) L (A, x, v) ∧ L.range = ⊤ := by
  let z : P' × (X × X) := (A, x, v)
  let F := linearFeaturePerturbedDirection h s g
  have hx : ContDiffAt ℝ ∞ (fun q : P' × (X × X) => q.2.1) z := contDiff_snd.contDiffAt.fst
  have hv' : ContDiffAt ℝ ∞ (fun q : P' × (X × X) => q.2.2) z := contDiff_snd.contDiffAt.snd
  let J (q : P' × (X × X)) : P' × X := (q.1, q.2.1)
  have hJ : ContDiffAt ℝ ∞ J z := contDiff_fst.contDiffAt.prodMk hx
  have hQ₀ : ContDiffAt ℝ ∞ (fun q : P' × X => linearFeaturePerturbedValue h s q.1 q.2) (J z) :=
    contDiffAt_linearFeaturePerturbedValue hh hs
  have hq : ContDiffAt ℝ ∞ (fun q : P' × (X × X) => linearFeaturePerturbedValue h s q.1 q.2.1) z :=
    hQ₀.comp z hJ
  have hDg := (hg.fderiv_right (m := ∞) (by simp)).comp z hq
  have hDh := ((hh.fderiv_right (m := ∞) (by simp)).comp z hx).clm_apply hv'
  have hDs := ((hs.fderiv_right (m := ∞) (by simp)).comp z hx).clm_apply hv'
  have hF : ContDiffAt ℝ ∞ F z := hDg.clm_apply
    (hDh.add (contDiff_fst.contDiffAt.clm_apply hDs))
  have hDer := hF.hasStrictFDerivAt_fderiv (by simp)
  refine ⟨fderiv ℝ F z, hDer, LinearMap.range_eq_top.mpr ?_⟩
  intro u
  obtain ⟨w, hw⟩ := hOnto u
  obtain ⟨B, hB₀, hB₁⟩ := hSep w
  let b : P' × (X × X) := (B, 0)
  let H (t : ℝ) : P' × (X × X) := (A + t • B, x, v)
  have hH : HasDerivAt H b 0 := by
    let L : ℝ →L[ℝ] (P' × (X × X)) := (ContinuousLinearMap.id ℝ ℝ).smulRight b
    have hL : HasFDerivAt (fun t : ℝ => z + L t) L 0 :=
      HasFDerivAt.const_add (𝕜 := ℝ) (f := (L : ℝ → (P' × (X × X)))) z L.hasFDerivAt
    simpa [H, L, z, b] using hL.hasDerivAt
  have hH0 : H 0 = z := by simp [H, z]
  have hFline (t : ℝ) : F (H t) = F z + t • u := by
    have hQ : linearFeaturePerturbedValue h s (A + t • B) x = linearFeaturePerturbedValue h s A x := by
      simp [linearFeaturePerturbedValue, add_apply, smul_apply, hB₀]
    change fderiv ℝ g (linearFeaturePerturbedValue h s (A + t • B) x)
      (fderiv ℝ h x v + (A + t • B) (fderiv ℝ s x v)) = F z + t • u
    rw [hQ, add_apply, smul_apply, hB₁, ← add_assoc, map_add, map_smul, hw]
    rfl
  have hComp : HasDerivAt (F ∘ H) (fderiv ℝ F z b) 0 :=
    hDer.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hH hH0.symm
  have hEq : F ∘ H = fun t : ℝ => F z + t • u := funext hFline
  rw [hEq] at hComp
  have hU : HasDerivAt (fun t : ℝ => F z + t • u) u 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add (F z))
  exact ⟨b, hComp.unique hU⟩


end LinearFeature

set_option maxHeartbeats 3500000 in
/-- If the coordinate map has nonzero derivative in the specified
direction, the vanishing-direction equation has surjective derivative
with respect to the affine perturbation. -/
theorem affinePerturbation_direction_regular
    {h : X → E} {s : X → V} {g : E → D} {A : P} {x v : X}
    (hh : ContDiffAt ℝ ∞ h x) (hs : ContDiffAt ℝ ∞ s x)
    (hg : ContDiffAt ℝ ∞ g (affinePerturbedValue h s A x))
    (hv : fderiv ℝ s x v ≠ 0)
    (hOnto : Surjective (fderiv ℝ g (affinePerturbedValue h s A x))) :
    ∃ L : (P × (X × X)) →L[ℝ] D,
      HasStrictFDerivAt (affinePerturbedDirection h s g) L (A, x, v) ∧ L.range = ⊤ := by
  let s' (x : X) : V × ℝ := (s x, 1)
  have hs' : ContDiffAt ℝ ∞ s' x := hs.prodMk contDiffAt_const
  have he (y d : X) : fderiv ℝ s' y d = (fderiv ℝ s y d, 0) := by
    by_cases hy : DifferentiableAt ℝ s y
    · rw [(hy.hasFDerivAt.prodMk (hasFDerivAt_const (1 : ℝ) y)).fderiv]
      rfl
    · have hy' : ¬ DifferentiableAt ℝ s' y := by
        intro hx
        have hd : DifferentiableAt ℝ (Prod.fst : V × ℝ → V) (s' y) := differentiableAt_fst
        exact hy (hd.comp y hx)
      rw [fderiv_zero_of_not_differentiableAt hy', fderiv_zero_of_not_differentiableAt hy]
      rfl
  have hSep (w : E) : ∃ B : P, B (s' x) = 0 ∧ B (fderiv ℝ s' x v) = w := by
    rw [he x v]
    exact exists_affinePerturbation_value_direction (s x) hv (0 : E) w
  have hDir : linearFeaturePerturbedDirection h s' g = affinePerturbedDirection h s g := by
    funext q
    change fderiv ℝ g (affinePerturbedValue h s q.1 q.2.1)
      (fderiv ℝ h q.2.1 q.2.2 + q.1 (fderiv ℝ s' q.2.1 q.2.2)) = affinePerturbedDirection h s g q
    rw [he]
    rfl
  rw [← hDir]
  exact linearFeaturePerturbation_direction_regular hh hs' hg hSep hOnto

end

end Uniruledness.AbelianCover
