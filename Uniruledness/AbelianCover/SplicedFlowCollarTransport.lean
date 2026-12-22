import Uniruledness.AbelianCover.RegularBandSpecifiedFlowProduct
import Uniruledness.AbelianCover.SmoothOpenChartVectorField
import Uniruledness.AbelianCover.FlowInModifiedRegularBand

/-! Within the common regular collar, the spliced flow and a
native flow have the same intersections with the height levels. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ
private abbrev Q (d : ℕ) := (J (Fin d → ℝ)).prod R

variable {I M W : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [T2Space M] [ChartedSpace (I → ℝ) M] [IsManifold (J (I → ℝ)) ∞ M]
  [TopologicalSpace W] [T2Space W] [ChartedSpace (I → ℝ) W] [IsManifold (J (I → ℝ)) ∞ W]

set_option maxHeartbeats 17600000 in
/-- After matching unit-height fields in the open collar, both flows meet
any other level of the collar at the same marked point. -/
theorem exists_splicedFlow_collar_transport
    (f : M → ℝ) (F : W → ℝ)
    (hf : ContMDiff (J (I → ℝ)) R ∞ f) (hF : ContMDiff (J (I → ℝ)) R ∞ F)
    (A : CompactGradientLikeFlow (D := I → ℝ) f) (H : CompactGradientLikeFlow (D := I → ℝ) F)
    (P : OpenPartialHomeomorph M W)
    (hP : ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ P P.source)
    (hPi : ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ P.symm P.target)
    {l a u : ℝ} (ha : a ∈ Ioo l u)
    (hS : f ⁻¹' Ioo l u ⊆ P.source) (hT : F ⁻¹' Ioo l u ⊆ P.target)
    (hPf : ∀ x ∈ P.source, F (P x) = f x)
    (hK : IsCompact (f ⁻¹' Icc l u)) (hL : IsCompact (F ⁻¹' Icc l u))
    (hPosA : ∀ x, f x ∈ Icc l u → (0 : ℝ) < mfderiv (J (I → ℝ)) R f x (A.field x))
    (hPosH : ∀ y, F y ∈ Icc l u → (0 : ℝ) < mfderiv (J (I → ℝ)) R F y (H.field y))
    {d : ℕ} (A₀ : RegularLevelAtlas (I := I) f a d) [Nonempty {x : M // f x = a}] :
    let V := openChartPushforwardField (D := I → ℝ) (E := I → ℝ) P A.field
    let sV (z : W) : ℝ := mfderiv (J (I → ℝ)) R F z (V z)
    let sH (z : W) : ℝ := mfderiv (J (I → ℝ)) R F z (H.field z)
    ∀ (_hLift : ∀ z, F z ∈ Ioo l u → (sH z)⁻¹ • H.field z = (sV z)⁻¹ • V z)
      (x : {x // f x = a}) {t : ℝ} (_ht : t ∈ Ioo l u),
      ∃ (s r : ℝ), f (A.flow (x.val, s)) = t ∧ H.flow (P x.val, r) = P (A.flow (x.val, s)) := by
  let := A₀.chartedSpace
  let := A₀.isManifold
  intro V sV sH hLift x t ht
  let X := {x // f x = a}
  obtain ⟨C, τ, hCS, hCT, hC, hCi, hτ, hOrbit, hHeight, _, hMark⟩ :=
    exists_regularBand_orbitChart f hf A.field A.smooth_field A.flow A.smooth_flow
      A.flow_zero A.integral_curve A.flow_add A.nonnegative_height hK hPosA ha A₀
  let K := C.trans P
  have hKC (z : X × ℝ) (hz : z ∈ C.source) : C z ∈ P.source := hS (hCT ▸ C.map_source hz)
  have hKS : K.source = (univ : Set X) ×ˢ Ioo l u := by
    rw [← hCS]
    ext z
    exact ⟨fun hz => hz.1, fun hz => ⟨hz, hKC z hz⟩⟩
  have hKT : K.target = F ⁻¹' Ioo l u := by
    ext y
    constructor
    · intro hy
      have hyP : y ∈ P.target := hy.1
      have hyC : P.symm y ∈ C.target := hy.2
      have hyVal : F y = f (P.symm y) :=
        (congrArg F (P.right_inv hyP)).symm.trans (hPf _ (P.map_target hyP))
      change F y ∈ Ioo l u
      rw [hyVal]
      exact (show P.symm y ∈ f ⁻¹' Ioo l u from hCT ▸ hyC)
    · intro hy
      have hyP : y ∈ P.target := hT hy
      have hyVal : f (P.symm y) = F y :=
        (hPf _ (P.map_target hyP)).symm.trans (congrArg F (P.right_inv hyP))
      have hyC : P.symm y ∈ f ⁻¹' Ioo l u := by
        change f (P.symm y) ∈ Ioo l u
        rw [hyVal]
        exact hy
      exact ⟨hyP, hCT.symm ▸ hyC⟩
  have hKSm : ContMDiffOn (Q d) (J (I → ℝ)) ∞ K K.source :=
    hP.comp (hC.mono inter_subset_left) (fun z hz => hz.2)
  have hKi : ContMDiffOn (J (I → ℝ)) (Q d) ∞ K.symm K.target :=
    hCi.comp (hPi.mono inter_subset_left) (fun y hy => hy.2)
  have hKH (z : X × ℝ) (hz : z ∈ K.source) : F (K z) = z.2 :=
    (hPf _ hz.2).trans (hHeight z hz.1)
  have hTime : ContMDiffOn (Q d) R ∞ (fun z : X × ℝ => τ (z.1.val, z.2)) C.source :=
    hτ.comp ((A₀.contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      (fun z hz => by
        have hz₀ : z.1.val ∈ f ⁻¹' Ioo l u := by change f z.1.val ∈ Ioo l u; rwa [z.1.property]
        have hz₁ : z ∈ (univ : Set X) ×ˢ Ioo l u := hCS ▸ hz
        exact ⟨hz₀, hz₁.2⟩)
  have hLiftK (y : W) (hy : y ∈ K.target) :
      H.field y = sH y • regularHeightChartLift (D := Fin d → ℝ) K y := by
    have hyP : y ∈ P.target := hy.1
    let z := P.symm y
    have hzC : z ∈ C.target := hy.2
    let p := C.symm z
    have hpS : p ∈ C.source := C.map_target hzC
    have hBack : C p = z := C.right_inv hzC
    have hTP : z ∈ P.source := P.map_target hyP
    have hGrad := mfderiv_comp p
      (hBack.symm ▸ (hP.contMDiffAt (P.open_source.mem_nhds hTP)).mdifferentiableAt (by simp))
      ((hC.contMDiffAt (C.open_source.mem_nhds hpS)).mdifferentiableAt (by simp))
    have hKUnit : regularHeightChartLift (D := Fin d → ℝ) K y =
        mfderiv (J (I → ℝ)) (J (I → ℝ)) P z (regularHeightChartLift (D := Fin d → ℝ) C z) := by
      have h := DFunLike.congr_fun hGrad (0, 1)
      change regularHeightChartLift (D := Fin d → ℝ) K y =
        mfderiv (J (I → ℝ)) (J (I → ℝ)) P (C p) (regularHeightChartLift (D := Fin d → ℝ) C z) at h
      rwa [hBack] at h
    have hzBand : z ∈ f ⁻¹' Ioo l u := hCT ▸ hzC
    have hUnitA := regularHeightChartLift_eq_normalized_field_of_orbitChart f hf A.field A.flow
      A.integral_curve C hC hHeight Subtype.val (fun z => τ (z.1.val, z.2))
      hTime hOrbit hzC (hPosA z (Ioo_subset_Icc_self hzBand))
    have hValV : sV y = mfderiv (J (I → ℝ)) R f z (A.field z) := by
      have h := openChartPushforwardField_heightSlope P hP hF hPf A.field hTP
      rwa [P.right_inv hyP] at h
    have hBandY : y ∈ F ⁻¹' Ioo l u := hKT ▸ hy
    have hs : 0 < sH y := hPosH y (Ioo_subset_Icc_self hBandY)
    have hUnit : (sH y)⁻¹ • H.field y = regularHeightChartLift (D := Fin d → ℝ) K y := by
      rw [hLift y hBandY, hKUnit, hUnitA, ← hValV]
      let DP : (I → ℝ) →L[ℝ] (I → ℝ) := mfderiv (J (I → ℝ)) (J (I → ℝ)) P z
      change (sV y)⁻¹ • DP (A.field z) = DP ((sV y)⁻¹ • A.field z)
      exact (map_smul DP _ _).symm
    rw [← hUnit, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  obtain ⟨r, hr⟩ := exists_flow_level_transport_along_regularHeightChart F hF H.field H.smooth_field
    H.flow H.smooth_flow H.flow_zero H.integral_curve H.nonnegative_height hL hPosH
    K hKS hKT hKSm hKi hKH sH hLiftK x ha ht
  let s := τ (x.val, t)
  have hs : f (A.flow (x.val, s)) = t := by
    rw [← hOrbit (x, t)]
    exact hHeight _ (hCS.symm ▸ ⟨mem_univ _, ht⟩)
  change H.flow (P (C (x, a)), r) = P (C (x, t)) at hr
  rw [hMark, hOrbit] at hr
  exact ⟨s, r, hs, hr⟩

end

end Uniruledness.AbelianCover
