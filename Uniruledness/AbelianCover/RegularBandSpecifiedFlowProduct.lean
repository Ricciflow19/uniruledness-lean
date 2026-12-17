import Uniruledness.AbelianCover.CompactRegularBandProduct
import Uniruledness.AbelianCover.RegularBandOrbitProduct
import Uniruledness.AbelianCover.FiniteMorseFlowConnectionElimination

/-! A regular height product can be chosen to follow a specified
ambient gradient-like flow. -/

namespace Uniruledness.AbelianCover

open Function Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev J (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := J ℝ

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [T2Space M] [ChartedSpace (I → ℝ) M] [IsManifold (J (I → ℝ)) ∞ M]

set_option maxHeartbeats 8000000 in
omit [DecidableEq I] [T2Space M] [IsManifold (J (I → ℝ)) ∞ M] in
/-- Restrict a regular-height product chart to its open height interval
and express it as a diffeomorphism between the corresponding open sets. -/
theorem exists_diffeomorph_of_regularHeightProductChart
    (f : M → ℝ) (hf : Continuous f) {l a u : ℝ} {d : ℕ}
    (A : RegularLevelAtlas (I := I) f a d) :
    letI := A.chartedSpace
    let T : Opens ℝ := ⟨Ioo l u, isOpen_Ioo⟩
    let X := {x // f x = a}
    ∀ (C : OpenPartialHomeomorph (X × ℝ) M)
      (_hS : C.source = (univ : Set X) ×ˢ Ioo l u) (_hT : C.target = f ⁻¹' Ioo l u)
      (_hC : ContMDiffOn ((J (Fin d → ℝ)).prod R) (J (I → ℝ)) ∞ C C.source)
      (_hCi : ContMDiffOn (J (I → ℝ)) ((J (Fin d → ℝ)).prod R) ∞ C.symm C.target)
      (_hF : ∀ z ∈ C.source, f (C z) = z.2),
      ∃ D : (X × T) ≃ₘ^∞⟮(J (Fin d → ℝ)).prod R, J (I → ℝ)⟯ regularHeightBand f hf l u,
        (∀ z, (D z).val = C (z.1, z.2.val)) ∧ ∀ z, f (D z).val = z.2.val := by
  let := A.chartedSpace
  intro T X C hS hT hC hCi hF
  let U := regularHeightBand f hf l u
  have hSrc (x : X × T) : (x.1, x.2.val) ∈ C.source :=
    hS.symm ▸ ⟨mem_univ _, x.2.property⟩
  have hTgt (x : U) : x.val ∈ C.target := hT.symm ▸ x.property
  have hMap (x : X × T) : C (x.1, x.2.val) ∈ U := by
    change C (x.1, x.2.val) ∈ f ⁻¹' Ioo l u
    rw [← hT]
    exact C.map_source (hSrc x)
  let ψ (x : X × T) : U := ⟨C (x.1, x.2.val), hMap x⟩
  let η (x : U) : X × T :=
    ((C.symm x.val).1, ⟨(C.symm x.val).2, (show C.symm x.val ∈ (univ : Set X) ×ˢ Ioo l u from
      hS ▸ C.map_target (hTgt x)).2⟩)
  have hψ : ContMDiff ((J (Fin d → ℝ)).prod R) (J (I → ℝ)) ∞ ψ := by
    apply (ContMDiff.subtypeVal_comp_iff U ψ).mp
    have hPair : ContMDiff ((J (Fin d → ℝ)).prod R) ((J (Fin d → ℝ)).prod R) ∞
        (fun z : X × T => (z.1, z.2.val)) :=
      contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)
    exact contMDiffOn_univ.mp (hC.comp hPair.contMDiffOn (fun x _ => hSrc x))
  have hη : ContMDiff (J (I → ℝ)) ((J (Fin d → ℝ)).prod R) ∞ η := by
    have hAi : ContMDiff (J (I → ℝ)) ((J (Fin d → ℝ)).prod R) ∞ (C.symm ∘ (Subtype.val : U → M)) :=
      contMDiffOn_univ.mp (hCi.comp contMDiff_subtype_val.contMDiffOn (fun x _ => hTgt x))
    exact (contMDiff_fst.comp hAi).prodMk
      ((ContMDiff.subtypeVal_comp_iff T (fun x => (η x).2)).mp (contMDiff_snd.comp hAi))
  let D : (X × T) ≃ₘ^∞⟮(J (Fin d → ℝ)).prod R, J (I → ℝ)⟯ U := {
    toFun := ψ
    invFun := η
    left_inv := fun x => Prod.ext (congrArg (fun y : X × ℝ => y.1) (C.left_inv (hSrc x)))
      (Subtype.ext (congrArg (fun y : X × ℝ => y.2) (C.left_inv (hSrc x))))
    right_inv := fun x => Subtype.ext (C.right_inv (hTgt x))
    contMDiff_toFun := hψ
    contMDiff_invFun := hη }
  exact ⟨D, fun _ => rfl, fun x => hF _ (hSrc x)⟩

set_option maxHeartbeats 8700000 in
/-- The diffeomorphism trivializing the band can follow the caller's flow
at every point, fixing the reference slice. -/
theorem exists_compactRegularBand_productDiffeomorph_following_flow
    (f : M → ℝ) (hf : ContMDiff (J (I → ℝ)) R ∞ f)
    (S : CompactGradientLikeFlow (D := I → ℝ) f)
    {l a u : ℝ} (ha : a ∈ Ioo l u) {d : ℕ}
    (A : RegularLevelAtlas (I := I) f a d)
    (hK : IsCompact (f ⁻¹' Icc l u))
    (hPos : ∀ x, f x ∈ Icc l u → (0 : ℝ) < mfderiv (J (I → ℝ)) R f x (S.field x))
    [Nonempty {x : M // f x = a}] :
    letI := A.chartedSpace
    let T : Opens ℝ := ⟨Ioo l u, isOpen_Ioo⟩
    let X := {x // f x = a}
    ∃ (C : OpenPartialHomeomorph (X × ℝ) M) (τ : M × ℝ → ℝ),
      C.source = (univ : Set X) ×ˢ Ioo l u ∧ C.target = f ⁻¹' Ioo l u ∧
      ContMDiffOn ((J (Fin d → ℝ)).prod R) (J (I → ℝ)) ∞ C C.source ∧
      ContMDiffOn (J (I → ℝ)) ((J (Fin d → ℝ)).prod R) ∞ C.symm C.target ∧
      ContMDiffOn ((J (I → ℝ)).prod R) R ∞ τ ((f ⁻¹' Ioo l u) ×ˢ Ioo l u) ∧
      (∀ z, C z = S.flow (z.1.val, τ (z.1.val, z.2))) ∧
      (∀ z ∈ C.source, f (C z) = z.2) ∧
      ∃ D : (X × T) ≃ₘ^∞⟮(J (Fin d → ℝ)).prod R, J (I → ℝ)⟯ regularHeightBand f hf.continuous l u,
        (∀ z, (D z).val = C (z.1, z.2.val)) ∧
        (∀ z, f (D z).val = z.2.val) ∧ ∀ x : X, (D (x, ⟨a, ha⟩)).val = x.val := by
  let := A.chartedSpace
  obtain ⟨C, τ, hCS, hCT, hC, hCi, hτ, hOrbit, hHeight, _, hCenter⟩ :=
    exists_regularBand_orbitChart f hf S.field S.smooth_field S.flow S.smooth_flow
      S.flow_zero S.integral_curve S.flow_add S.nonnegative_height hK hPos ha A
  obtain ⟨D, hD, hDF⟩ := exists_diffeomorph_of_regularHeightProductChart f hf.continuous A C hCS hCT hC hCi hHeight
  exact ⟨C, τ, hCS, hCT, hC, hCi, hτ, hOrbit, hHeight, D, hD, hDF, fun x => (hD (x, ⟨a, ha⟩)).trans (hCenter x)⟩

end

end Uniruledness.AbelianCover
