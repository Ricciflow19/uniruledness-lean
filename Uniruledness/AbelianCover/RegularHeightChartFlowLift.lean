import Uniruledness.AbelianCover.RegularBandOrbitProduct
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-! Push the unit time direction through a regular-height
product chart. For an orbit chart, this lift is the given
vector field divided by its height slope. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D E N M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace N] [ChartedSpace D N] [IsManifold 𝓘(ℝ, D) ∞ N]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ
private abbrev ProductModel (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] :=
  (Model D).prod R

private theorem contMDiff_secondUnitSection :
    ContMDiff (ProductModel D) ((ProductModel D).prod (Model (D × ℝ))) ∞
      (fun z : N × ℝ => (TotalSpace.mk' (D × ℝ) z (0, 1) :
        TangentBundle (ProductModel D) (N × ℝ))) := by
  have hReal : ContMDiff R (R.prod R) ∞
      (fun t : ℝ => (TotalSpace.mk' ℝ t (1 : ℝ) : TangentBundle R ℝ)) := by
    intro t
    let Z := trivializationAt ℝ (TangentSpace (M := ℝ) R) t
    let W (x : ℝ) : TangentSpace R x := (1 : ℝ)
    have hZ := mem_baseSet_trivializationAt ℝ (TangentSpace (M := ℝ) R) t
    apply (Bundle.Trivialization.contMDiffAt_section_iff (s := W) Z hZ).mpr
    apply (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    exact Eventually.of_forall fun x => by
      change (Z ⟨x, W x⟩).2 = (1 : ℝ)
      rw [trivializationAt_model_space_apply]
  have hN : ContMDiff (Model D) ((Model D).prod (Model D)) ∞
      (fun x : N => (TotalSpace.mk' D x (0 : TangentSpace (Model D) x) :
        TangentBundle (Model D) N)) :=
    contMDiff_zeroSection ℝ (TangentSpace (M := N) (Model D))
  exact (contMDiff_equivTangentBundleProd_symm (I := Model D) (I' := R) (n := ∞)).comp
    ((hN.comp contMDiff_fst).prodMk (hReal.comp contMDiff_snd))

/-- The pushforward of the second coordinate time direction. -/
def regularHeightChartLift (C : OpenPartialHomeomorph (N × ℝ) M) (x : M) :
    TangentSpace (Model E) x := mfderiv (ProductModel D) (Model E) C (C.symm x) (0, 1)

set_option maxHeartbeats 3400000 in
/-- A height product chart provides a smooth lift of unit height
speed on its target. -/
theorem contMDiffOn_regularHeightChartLift
    (C : OpenPartialHomeomorph (N × ℝ) M)
    (hC : ContMDiffOn (ProductModel D) (Model E) ∞ C C.source)
    (hCi : ContMDiffOn (Model E) (ProductModel D) ∞ C.symm C.target) :
    ContMDiffOn (Model E) ((Model E).prod (Model E)) ∞
      (fun x => TotalSpace.mk' E x (regularHeightChartLift (D := D) (E := E) C x)) C.target := by
  intro x hx
  have hy : C.symm x ∈ C.source := C.map_target hx
  have hAt := hC.contMDiffAt (C.open_source.mem_nhds hy)
  have hAtInv := hCi.contMDiffAt (C.open_target.mem_nhds hx)
  let Z : TangentBundle (ProductModel D) (N × ℝ) := TotalSpace.mk' (D × ℝ) (C.symm x) (0, 1)
  have hT := hAt.contMDiffAt_tangentMap (X := Z) (by simp : ∞ + 1 ≤ ∞)
  have hInput := (contMDiff_secondUnitSection (D := D) (N := N) (C.symm x)).comp x hAtInv
  apply ContMDiffAt.contMDiffWithinAt
  apply (hT.comp x hInput).congr_of_eventuallyEq
  filter_upwards [C.open_target.eventually_mem hx] with y hy'
  change TotalSpace.mk' E y (regularHeightChartLift (D := D) (E := E) C y) =
    TotalSpace.mk' E (C (C.symm y)) (mfderiv (ProductModel D) (Model E) C (C.symm y) (0, 1))
  rw [C.right_inv hy']
  rfl

omit [IsManifold 𝓘(ℝ, D) ∞ N] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The pushforward of the vertical direction increases the
height at unit speed. -/
theorem mfderiv_regularHeightChartLift_eq_one
    (f : M → ℝ) (hf : ContMDiff (Model E) R ∞ f)
    (C : OpenPartialHomeomorph (N × ℝ) M)
    (hC : ContMDiffOn (ProductModel D) (Model E) ∞ C C.source)
    (hHeight : ∀ z ∈ C.source, f (C z) = z.2)
    {x : M} (hx : x ∈ C.target) :
    mfderiv (Model E) R f x (regularHeightChartLift (D := D) (E := E) C x) = (1 : ℝ) := by
  let z := C.symm x
  have hz : z ∈ C.source := C.map_target hx
  have hAt := (hC.contMDiffAt (C.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  have hEq : f ∘ C =ᶠ[𝓝 z] (Prod.snd : N × ℝ → ℝ) :=
    (C.open_source.eventually_mem hz).mono hHeight
  have hChain := mfderiv_comp z ((hf (C z)).mdifferentiableAt (by simp)) hAt
  rw [hEq.mfderiv_eq, mfderiv_snd] at hChain
  have h := congrArg (fun L : (D × ℝ) →L[ℝ] ℝ => L (0, 1)) hChain
  change (1 : ℝ) = mfderiv (Model E) R f (C (C.symm x))
    (regularHeightChartLift (D := D) (E := E) C x) at h
  rw [C.right_inv hx] at h
  exact h.symm

set_option maxHeartbeats 4700000 in
omit [IsManifold 𝓘(ℝ, D) ∞ N] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- If a height product chart follows the specified flow, its
unit lift is the given field normalized by the height slope. -/
theorem regularHeightChartLift_eq_normalized_field_of_orbitChart
    (f : M → ℝ) (hf : ContMDiff (Model E) R ∞ f)
    (W : ∀ x : M, TangentSpace (Model E) x) (Φ : M × ℝ → M)
    (hFlow : ∀ p, IsMIntegralCurve (I := Model E) (fun t => Φ (p, t)) W)
    (C : OpenPartialHomeomorph (N × ℝ) M)
    (hC : ContMDiffOn (ProductModel D) (Model E) ∞ C C.source)
    (hHeight : ∀ z ∈ C.source, f (C z) = z.2)
    (e : N → M) (τ : N × ℝ → ℝ)
    (hτ : ContMDiffOn (ProductModel D) R ∞ τ C.source)
    (hOrbit : ∀ z, C z = Φ (e z.1, τ z))
    {x : M} (hx : x ∈ C.target) (hPos : (0 : ℝ) < mfderiv (Model E) R f x (W x)) :
    let slope : ℝ := mfderiv (Model E) R f x (W x)
    regularHeightChartLift (D := D) (E := E) C x = slope⁻¹ • W x := by
  let slope : ℝ := mfderiv (Model E) R f x (W x)
  change regularHeightChartLift (D := D) (E := E) C x = slope⁻¹ • W x
  let z := C.symm x
  let α (t : ℝ) := τ (z.1, t)
  have hz : z ∈ C.source := C.map_target hx
  have hPath : HasMFDerivAt R (ProductModel D) (fun t : ℝ => (z.1, t)) z.2
      (ContinuousLinearMap.inr ℝ D ℝ) := by
    have hc : HasMFDerivAt R (Model D) (fun _ : ℝ => z.1) z.2 0 :=
      hasMFDerivAt_const _ _
    have hi : HasMFDerivAt R R (id : ℝ → ℝ) z.2 (ContinuousLinearMap.id ℝ ℝ) :=
      hasMFDerivAt_id _
    exact (hc.prodMk hi).congr_mfderiv (ContinuousLinearMap.ext fun _ => rfl)
  have hα : MDifferentiableAt R R α z.2 :=
    ((hτ.contMDiffAt (C.open_source.mem_nhds hz)).mdifferentiableAt (by simp)).comp z.2
      hPath.mdifferentiableAt
  have hD := ((hC.contMDiffAt (C.open_source.mem_nhds hz)).mdifferentiableAt (by simp)).hasMFDerivAt.comp
    z.2 hPath
  have hOrbitPath : (C ∘ fun t : ℝ => (z.1, t)) = (fun t => Φ (e z.1, t)) ∘ α :=
    funext fun t => hOrbit (z.1, t)
  have hFlowD := (hFlow (e z.1) (α z.2)).comp z.2 hα.hasMFDerivAt
  have hDer := hD.mfderiv
  rw [hOrbitPath, hFlowD.mfderiv] at hDer
  let k : ℝ := mfderiv R R α z.2 (1 : ℝ)
  have heq : regularHeightChartLift (D := D) (E := E) C x = k • W x := by
    have h := congrArg (fun L : ℝ →L[ℝ] E => L 1) hDer.symm
    change regularHeightChartLift (D := D) (E := E) C x = k • W (Φ (e z.1, α z.2)) at h
    have hY : Φ (e z.1, α z.2) = x := (hOrbit z).symm.trans (C.right_inv hx)
    rwa [hY] at h
  have hs := mfderiv_regularHeightChartLift_eq_one f hf C hC hHeight hx
  rw [heq, map_smul] at hs
  have hMul : k * slope = 1 := hs
  have hSlope : 0 < slope := hPos
  have hk : k = slope⁻¹ :=
    (eq_div_iff hSlope.ne').mpr hMul |>.trans (one_div _)
  rwa [hk] at heq

end

end Uniruledness.AbelianCover
