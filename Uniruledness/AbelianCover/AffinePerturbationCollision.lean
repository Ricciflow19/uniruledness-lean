import Uniruledness.AbelianCover.AffinePerturbationParameters
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! The coordinate collision equation for an affine perturbation is
regular when the two underlying input points have distinct Euclidean
coordinates and the target coordinate maps are submersions. -/

namespace Uniruledness.AbelianCover

open ContinuousLinearMap Function
open scoped ContDiff

noncomputable section

variable {V E D X Y : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Evaluate an affine perturbation of a Euclidean-valued map. -/
def affinePerturbedValue (h : X → E) (s : X → V) (A : (V × ℝ) →L[ℝ] E) (x : X) : E :=
  h x + A (s x, 1)

local notation "P" => (V × ℝ) →L[ℝ] E

theorem hasFDerivAt_affinePerturbedValue_parameter
    (h : X → E) (s : X → V) (A : P) (x : X) :
    HasFDerivAt (fun B : P => affinePerturbedValue h s B x)
      (ContinuousLinearMap.apply ℝ E (s x, (1 : ℝ))) A := by
  let L : P →L[ℝ] E := ContinuousLinearMap.apply ℝ E (s x, (1 : ℝ))
  change HasFDerivAt (fun B : P => h x + L B) L A
  exact HasFDerivAt.const_add (𝕜 := ℝ) (f := (L : P → E)) (h x) L.hasFDerivAt

variable [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem contDiffAt_affinePerturbedValue
    {h : X → E} {s : X → V} {a : P × X}
    (hh : ContDiffAt ℝ ∞ h a.2) (hs : ContDiffAt ℝ ∞ s a.2) :
    ContDiffAt ℝ ∞ (fun z : P × X => affinePerturbedValue h s z.1 z.2) a := by
  exact (hh.comp a contDiff_snd.contDiffAt).add
    (contDiff_fst.contDiffAt.clm_apply ((hs.comp a contDiff_snd.contDiffAt).prodMk contDiffAt_const))


section LinearFeature

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "P'" => W →L[ℝ] E

/-- Perturb a map by a linear parameter evaluated on a
specified feature vector. -/
def linearFeaturePerturbedValue (h : X → E) (s : X → W) (A : P') (x : X) : E :=
  h x + A (s x)

theorem hasFDerivAt_linearFeaturePerturbedValue_parameter
    (h : X → E) (s : X → W) (A : P') (x : X) :
    HasFDerivAt (fun B : P' => linearFeaturePerturbedValue h s B x)
      (ContinuousLinearMap.apply ℝ E (s x)) A := by
  let L := ContinuousLinearMap.apply ℝ E (s x)
  change HasFDerivAt (fun B : P' => h x + L B) L A
  exact L.hasFDerivAt.const_add (h x)

theorem contDiffAt_linearFeaturePerturbedValue
    {h : X → E} {s : X → W} {a : P' × X}
    (hh : ContDiffAt ℝ ∞ h a.2) (hs : ContDiffAt ℝ ∞ s a.2) :
    ContDiffAt ℝ ∞ (fun z : P' × X => linearFeaturePerturbedValue h s z.1 z.2) a :=
  (hh.comp a contDiff_snd.contDiffAt).add
    (contDiff_fst.contDiffAt.clm_apply (hs.comp a contDiff_snd.contDiffAt))

set_option backward.isDefEq.respectTransparency false in
/-- If a perturbation can change the first feature evaluation
while keeping the second fixed, their collision equation is regular. -/
theorem linearFeaturePerturbation_collision_regular
    {h₁ : X → E} {h₂ : Y → E} {s₁ : X → W} {s₂ : Y → W}
    {g : E → D} {A : P'} {x : X} {y : Y}
    (hh₁ : ContDiffAt ℝ ∞ h₁ x) (hh₂ : ContDiffAt ℝ ∞ h₂ y)
    (hs₁ : ContDiffAt ℝ ∞ s₁ x) (hs₂ : ContDiffAt ℝ ∞ s₂ y)
    (hSep : ∀ w : E, ∃ B : P', B (s₁ x) = w ∧ B (s₂ y) = 0)
    (hg₁ : ContDiffAt ℝ ∞ g (linearFeaturePerturbedValue h₁ s₁ A x))
    (hg₂ : ContDiffAt ℝ ∞ g (linearFeaturePerturbedValue h₂ s₂ A y))
    (hOnto : Surjective (fderiv ℝ g (linearFeaturePerturbedValue h₁ s₁ A x))) :
    ∃ L : (P' × (X × Y)) →L[ℝ] D,
      HasStrictFDerivAt
        (fun z : P' × (X × Y) =>
          g (linearFeaturePerturbedValue h₁ s₁ z.1 z.2.1) - g (linearFeaturePerturbedValue h₂ s₂ z.1 z.2.2))
        L (A, x, y) ∧ L.range = ⊤ := by
  let z : P' × (X × Y) := (A, x, y)
  let F (z : P' × (X × Y)) :=
    g (linearFeaturePerturbedValue h₁ s₁ z.1 z.2.1) - g (linearFeaturePerturbedValue h₂ s₂ z.1 z.2.2)
  have hJ₁ : ContDiffAt ℝ ∞ (fun z : P' × (X × Y) => (z.1, z.2.1)) z :=
    contDiff_fst.contDiffAt.prodMk (contDiff_snd.contDiffAt.fst)
  have hJ₂ : ContDiffAt ℝ ∞ (fun z : P' × (X × Y) => (z.1, z.2.2)) z :=
    contDiff_fst.contDiffAt.prodMk (contDiff_snd.contDiffAt.snd)
  have hF : ContDiffAt ℝ ∞ F z :=
    (hg₁.comp z ((contDiffAt_linearFeaturePerturbedValue (a := (A, x)) hh₁ hs₁).comp z hJ₁)).sub
      (hg₂.comp z ((contDiffAt_linearFeaturePerturbedValue (a := (A, y)) hh₂ hs₂).comp z hJ₂))
  have hDer := hF.hasStrictFDerivAt_fderiv (by simp)
  refine ⟨fderiv ℝ F z, hDer, LinearMap.range_eq_top.mpr ?_⟩
  intro v
  obtain ⟨w, hw⟩ := hOnto v
  obtain ⟨B, hB₁, hB₂⟩ := hSep w
  have hIn : HasFDerivAt (fun B : P' => (B, x, y)) (inl ℝ P' (X × Y)) A :=
    hasFDerivAt_prodMk_left (𝕜 := ℝ) A (x, y)
  have hD : HasFDerivAt F (fderiv ℝ F z) (A, x, y) := hDer.hasFDerivAt
  have hRestrict := HasFDerivAt.comp (𝕜 := ℝ) (E := P') (F := P' × (X × Y)) (G := D)
    (f := fun B : P' => (B, x, y)) (g := F)
    (f' := inl ℝ P' (X × Y)) (g' := fderiv ℝ F z) A hD hIn
  have hG₁ := HasFDerivAt.comp (𝕜 := ℝ) A (hg₁.differentiableAt (by simp)).hasFDerivAt
    (hasFDerivAt_linearFeaturePerturbedValue_parameter h₁ s₁ A x)
  have hG₂ := HasFDerivAt.comp (𝕜 := ℝ) A (hg₂.differentiableAt (by simp)).hasFDerivAt
    (hasFDerivAt_linearFeaturePerturbedValue_parameter h₂ s₂ A y)
  have hEq := hRestrict.unique (hG₁.sub hG₂)
  refine ⟨(B, 0), ?_⟩
  have h := DFunLike.congr_fun hEq B
  change fderiv ℝ F z (B, 0) =
    fderiv ℝ g (linearFeaturePerturbedValue h₁ s₁ A x) (B (s₁ x)) -
      fderiv ℝ g (linearFeaturePerturbedValue h₂ s₂ A y) (B (s₂ y)) at h
  change fderiv ℝ F z (B, 0) = v
  rw [h, hB₁, hB₂, map_zero, sub_zero, hw]


end LinearFeature

set_option backward.isDefEq.respectTransparency false in
/-- At a collision, regularity of the equation follows from independent
variation of the two affine evaluations. -/
theorem affinePerturbation_collision_regular
    {h₁ : X → E} {h₂ : Y → E} {s₁ : X → V} {s₂ : Y → V}
    {g : E → D} {A : P} {x : X} {y : Y}
    (hh₁ : ContDiffAt ℝ ∞ h₁ x) (hh₂ : ContDiffAt ℝ ∞ h₂ y)
    (hs₁ : ContDiffAt ℝ ∞ s₁ x) (hs₂ : ContDiffAt ℝ ∞ s₂ y)
    (hSep : s₁ x ≠ s₂ y)
    (hg₁ : ContDiffAt ℝ ∞ g (affinePerturbedValue h₁ s₁ A x))
    (hg₂ : ContDiffAt ℝ ∞ g (affinePerturbedValue h₂ s₂ A y))
    (hOnto : Surjective (fderiv ℝ g (affinePerturbedValue h₁ s₁ A x))) :
    ∃ L : (P × (X × Y)) →L[ℝ] D,
      HasStrictFDerivAt
        (fun z : P × (X × Y) =>
          g (affinePerturbedValue h₁ s₁ z.1 z.2.1) - g (affinePerturbedValue h₂ s₂ z.1 z.2.2))
        L (A, x, y) ∧ L.range = ⊤ := by
  exact linearFeaturePerturbation_collision_regular hh₁ hh₂
    (hs₁.prodMk contDiffAt_const) (hs₂.prodMk contDiffAt_const)
    (fun w => exists_affinePerturbation_two_values hSep w (0 : E)) hg₁ hg₂ hOnto

end

end Uniruledness.AbelianCover
