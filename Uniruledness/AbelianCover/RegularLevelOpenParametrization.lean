import Uniruledness.AbelianCover.RegularLevelManifold
import Uniruledness.AbelianCover.OpenSubsetLocalDiffeomorph
import Uniruledness.AbelianCover.LocalDiffeomorphismOpenRange

/-! A height-level parametrization is a local diffeomorphism when
its inverse is supplied in an open part of the ambient manifold. -/

namespace Uniruledness.AbelianCover

open Function Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

variable {I M E H P : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace P]
  [ChartedSpace H P] {J : ModelWithCorners ℝ E H}

private abbrev Model (I : Type) [Fintype I] := 𝓘(ℝ, I → ℝ)

set_option maxHeartbeats 6500000 in
/-- An open embedded parametrization of a regular level is a
local diffeomorphism if the inverse extends smoothly on an open
ambient neighborhood of the parametrized image. -/
theorem RegularLevelAtlas.isLocalDiffeomorph_of_openParametrization
    {f : M → ℝ} {t : ℝ} {d : ℕ} (A : RegularLevelAtlas (I := I) f t d)
    (ψ : P → {x // f x = t}) (hψ : IsOpenEmbedding ψ)
    (hF : ContMDiff J (Model I) ∞ (Subtype.val ∘ ψ))
    (O : Opens M) (k : O → P) (hk : ContMDiff (Model I) J ∞ k)
    (hO : ∀ x, (ψ x).val ∈ O)
    (hInv : ∀ x, k ⟨(ψ x).val, hO x⟩ = x) :
    letI := A.chartedSpace
    IsLocalDiffeomorph J (Model (Fin d)) ∞ ψ := by
  let := A.chartedSpace
  let := A.isManifold
  let U : Opens {x // f x = t} := ⟨range ψ, hψ.isOpen_range⟩
  let T : P ≃ₜ U := hψ.isEmbedding.toHomeomorph
  let j (y : U) : O := ⟨y.val.val, by
    obtain ⟨x, hx⟩ := y.property
    rw [← hx]
    exact hO x⟩
  have hJ : ContMDiff (Model (Fin d)) (Model I) ∞ j :=
    (ContMDiff.subtypeVal_comp_iff O j).mp (A.contMDiff_subtype_val.comp (_root_.contMDiff_subtype_val (U := U)))
  have hK (y : U) : k (j y) = T.symm y := by
    obtain ⟨x, rfl⟩ := T.surjective y
    rw [T.symm_apply_apply]
    exact hInv x
  let D : P ≃ₘ^∞⟮J, Model (Fin d)⟯ U :=
    { toEquiv := T.toEquiv
      contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff U T).mp ((A.contMDiff_into_iff J ψ).mpr hF)
      contMDiff_invFun := (hk.comp hJ).congr (fun y => (hK y).symm) }
  exact isLocalDiffeomorph_inclusion_comp_diffeomorph U D

set_option maxHeartbeats 8100000 in
/-- Smooth coordinate maps on one open piece are sufficient to
check a regular-level parametrization in the whole manifold. -/
theorem RegularLevelAtlas.isLocalDiffeomorph_of_pieceParametrization
    {f : M → ℝ} {t : ℝ} {d : ℕ} (A : RegularLevelAtlas (I := I) f t d)
    {D Q : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace Q] [ChartedSpace D Q] [IsManifold 𝓘(ℝ, D) ∞ Q]
    (i : Q → M) (hi : IsLocalDiffeomorph 𝓘(ℝ, D) (Model I) ∞ i) (hInj : Injective i)
    (φ : P → Q) (hφ : ContMDiff J 𝓘(ℝ, D) ∞ φ)
    (ψ : P → {x // f x = t}) (hψ : IsOpenEmbedding ψ)
    (hImage : ∀ x, (ψ x).val = i (φ x))
    (O : Opens Q) (k : O → P) (hk : ContMDiff 𝓘(ℝ, D) J ∞ k)
    (hO : ∀ x, φ x ∈ O) (hInv : ∀ x, k ⟨φ x, hO x⟩ = x) :
    letI := A.chartedSpace
    IsLocalDiffeomorph J (Model (Fin d)) ∞ ψ := by
  let := A.chartedSpace
  let g : O → M := i ∘ Subtype.val
  have hg : IsLocalDiffeomorph 𝓘(ℝ, D) (Model I) ∞ g := fun x =>
    (isLocalDiffeomorph_opensInclusion (I := 𝓘(ℝ, D)) O x).comp _ _ (hi x.val)
  let D₀ := IsLocalDiffeomorph.diffeomorphToOpenRange hg (hInj.comp Subtype.val_injective)
  let O' := hg.image
  have hO' (x : P) : (ψ x).val ∈ O' := ⟨⟨φ x, hO x⟩, (hImage x).symm⟩
  let k' : O' → P := k ∘ D₀.symm
  have hk' : ContMDiff (Model I) J ∞ k' := hk.comp D₀.symm.contMDiff
  have hInv' (x : P) : k' ⟨(ψ x).val, hO' x⟩ = x := by
    have hD₀ : D₀ (⟨φ x, hO x⟩ : O) = ⟨(ψ x).val, hO' x⟩ := Subtype.ext (hImage x).symm
    change k (D₀.symm ⟨(ψ x).val, hO' x⟩) = x
    rw [← hD₀, D₀.symm_apply_apply]
    exact hInv x
  exact A.isLocalDiffeomorph_of_openParametrization ψ hψ ((hi.contMDiff.comp hφ).congr hImage)
    O' k' hk' hO' hInv'

end

end Uniruledness.AbelianCover
