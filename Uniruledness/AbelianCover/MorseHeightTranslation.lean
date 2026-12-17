import Uniruledness.AbelianCover.CompactMorseBandPSC
import Uniruledness.AbelianCover.FiniteMorseFlowConnectionElimination

/-! Translating a Morse height changes only the labels of its levels. -/

namespace Uniruledness.AbelianCover

open Function Set
open scoped ContDiff Manifold

noncomputable section

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold (J (I → ℝ)) ∞ M]

omit [DecidableEq I] [IsManifold (J (I → ℝ)) ∞ M] in
private theorem mfderiv_height_add_const (c : ℝ) {f : M → ℝ}
    (hf : ContMDiff (J (I → ℝ)) R ∞ f) (x : M) :
    mfderiv (J (I → ℝ)) R (fun y => c + f y) x = mfderiv (J (I → ℝ)) R f x := by
  change mfderiv (J (I → ℝ)) R ((fun _ : M => c) + f) x = mfderiv (J (I → ℝ)) R f x
  rw [mfderiv_add mdifferentiableAt_const ((hf x).mdifferentiableAt (by simp)), mfderiv_const]
  let F : (I → ℝ) →L[ℝ] ℝ := mfderiv (J (I → ℝ)) R f x
  change (0 : (I → ℝ) →L[ℝ] ℝ) + F = F
  exact zero_add _

/-- The translated level is identified with the old one by the identity
on the underlying points, smooth for either regular-level atlas. -/
theorem exists_regularLevel_heightTranslation
    {f : M → ℝ} (hf : ContMDiff (J (I → ℝ)) R ∞ f) (c : ℝ) {t s : ℝ} (hs : c + t = s) {d : ℕ}
    (A : RegularLevelAtlas (I := I) f t d) (hDim : Fintype.card I = d + 1)
    (hReg : ∀ x, f x = t → mfderiv (J (I → ℝ)) R f x ≠ 0) :
    let g : M → ℝ := fun x => c + f x
    ∃ (B : RegularLevelAtlas (I := I) g s d),
      letI := A.chartedSpace
      letI := B.chartedSpace
      ∃ D : {x // f x = t} ≃ₘ^∞⟮J (Fin d → ℝ), J (Fin d → ℝ)⟯ {x // g x = s},
        ∀ x, (D x).val = x.val := by
  subst s
  intro g
  have hg : ContMDiff (J (I → ℝ)) R ∞ g := contMDiff_const.add hf
  have hEq (x : M) : g x = c + t ↔ f x = t := add_right_inj c
  have hReg' (x : M) (hx : g x = c + t) : mfderiv (J (I → ℝ)) R g x ≠ 0 := by
    change mfderiv (J (I → ℝ)) R (fun y => c + f y) x ≠ 0
    rw [mfderiv_height_add_const c hf x]
    exact hReg x ((hEq x).mp hx)
  obtain ⟨B⟩ := exists_regularLevelAtlas g _ d hDim hg hReg'
  let := A.chartedSpace
  let := B.chartedSpace
  let ψ (x : {x // f x = t}) : {x // g x = c + t} := ⟨x.val, (hEq x.val).mpr x.property⟩
  let η (x : {x // g x = c + t}) : {x // f x = t} := ⟨x.val, (hEq x.val).mp x.property⟩
  let D : {x // f x = t} ≃ₘ^∞⟮J (Fin d → ℝ), J (Fin d → ℝ)⟯ {x // g x = c + t} := {
    toFun := ψ
    invFun := η
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext rfl
    contMDiff_toFun := (B.contMDiff_into_iff (J (Fin d → ℝ)) ψ).mpr A.contMDiff_subtype_val
    contMDiff_invFun := (A.contMDiff_into_iff (J (Fin d → ℝ)) η).mpr B.contMDiff_subtype_val }
  exact ⟨B, D, fun _ => rfl⟩

omit [DecidableEq I] [IsManifold (J (I → ℝ)) ∞ M] in
/-- A constant shift leaves the critical set and its chart signatures
unchanged. Its compact bands are the translates of the original bands. -/
theorem heightTranslation_data {f : M → ℝ} (hf : ContMDiff (J (I → ℝ)) R ∞ f) (c : ℝ) :
    let g : M → ℝ := fun x => c + f x
    ContMDiff (J (I → ℝ)) R ∞ g ∧
    (∀ x, mfderiv (J (I → ℝ)) R g x = mfderiv (J (I → ℝ)) R f x) ∧
    (∀ lo hi, g ⁻¹' Icc lo hi = f ⁻¹' Icc (lo - c) (hi - c)) ∧
    ∀ (x : M) (d : ℕ), HasPSCMorseChart (I := I) f x d → HasPSCMorseChart (I := I) g x d := by
  intro g
  refine ⟨contMDiff_const.add hf, mfderiv_height_add_const c hf, ?_, ?_⟩
  · intro lo hi
    ext x
    change (lo ≤ c + f x ∧ c + f x ≤ hi) ↔ (lo - c ≤ f x ∧ f x ≤ hi - c)
    constructor
    · rintro ⟨hl, hh⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hl, hh⟩
      exact ⟨by linarith, by linarith⟩
  · intro x d h
    obtain ⟨k, j, e, hk, hj, hDim, hp, h₀, he, hei, hQ⟩ := h
    refine ⟨k, j, e, hk, hj, hDim, hp, h₀, he, hei, ?_⟩
    intro y hy
    change c + f y = c + f x + quadraticMorseFunction (e y)
    rw [hQ y hy, add_assoc]

/-- A translation of the height leaves the same complete gradient-like flow. -/
def CompactGradientLikeFlow.translateHeight {f : M → ℝ}
    (A : CompactGradientLikeFlow (D := I → ℝ) f) (hf : ContMDiff (J (I → ℝ)) R ∞ f) (c : ℝ) :
    CompactGradientLikeFlow (D := I → ℝ) (fun x => c + f x) where
  field := A.field
  flow := A.flow
  support := A.support
  compact_support := A.compact_support
  zero_off_support := A.zero_off_support
  smooth_field := A.smooth_field
  smooth_flow := A.smooth_flow
  flow_zero := A.flow_zero
  integral_curve := A.integral_curve
  flow_add := A.flow_add
  nonnegative_height x :=
    (mfderiv_height_add_const c hf x).symm ▸ A.nonnegative_height x

end

end Uniruledness.AbelianCover
