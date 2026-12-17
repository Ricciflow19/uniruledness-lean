import Uniruledness.AbelianCover.MorseGradientChartFlowCompatibility
import Uniruledness.AbelianCover.SmoothOpenChartVectorField
import Uniruledness.AbelianCover.FiniteMorseFlowConnectionElimination

/-! The model gradient is determined by its time-zero flow germ
and transports under height-compatible open chart identifications. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev J (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := J ℝ

variable {E V D F M N : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace D M] [TopologicalSpace N] [ChartedSpace F N]

/-- A flow agreeing with the quadratic model locally in time
has the chart gradient as its vector field throughout the modeled open set. -/
theorem field_eq_morseChartGradient_of_local_flow
    [IsManifold (J D) ∞ M]
    (f : M → ℝ) (A : CompactGradientLikeFlow (D := D) f)
    (c : OpenPartialHomeomorph M (E × V))
    (hci : ContMDiffOn (J (E × V)) (J D) ∞ c.symm c.target)
    {U : Set M} (hU : IsOpen U) (hUS : U ⊆ c.source)
    (hModel : ∀ z : E × V, ∀ {a b : ℝ}, (0 : ℝ) ∈ Ioo a b →
      (∀ t ∈ Ioo a b, quadraticMorseGradientFlow t z ∈ c.target ∧
        c.symm (quadraticMorseGradientFlow t z) ∈ U) →
      ∀ t ∈ Ioo a b, A.flow (c.symm z, t) = c.symm (quadraticMorseGradientFlow t z)) :
    ∀ x ∈ U, A.field x = morseChartGradientField c x := by
  intro x hx
  let z := c x
  let γ (t : ℝ) := quadraticMorseGradientFlow t z
  have hz : z ∈ c '' U := mem_image_of_mem c hx
  have hcz : c.symm z = x := c.left_inv (hUS hx)
  have hγ : Continuous γ := continuous_iff_continuousAt.mpr
    (fun t => (hasDerivAt_quadraticMorseGradientFlow z t).continuousAt)
  have hOpen := c.isOpen_image_of_subset_source hU hUS
  have hNear : γ ⁻¹' (c '' U) ∈ 𝓝 (0 : ℝ) := by
    refine (hOpen.preimage hγ).mem_nhds ?_
    change quadraticMorseGradientFlow 0 z ∈ c '' U
    rwa [quadraticMorseGradientFlow_zero]
  obtain ⟨a, b, h₀, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hNear
  have hDomain (t : ℝ) (ht : t ∈ Ioo a b) : γ t ∈ c.target ∧ c.symm (γ t) ∈ U := by
    obtain ⟨y, hy, he⟩ := hab ht
    rw [← he, c.left_inv (hUS hy)]
    exact ⟨c.map_source (hUS hy), hy⟩
  have hAgree : (fun t => A.flow (x, t)) =ᶠ[𝓝 (0 : ℝ)] c.symm ∘ γ := by
    filter_upwards [isOpen_Ioo.eventually_mem h₀] with t ht
    exact hcz ▸ hModel z h₀ hDomain t ht
  have hA := A.integral_curve x (0 : ℝ)
  have hB := isMIntegralCurveOn_quadraticMorseGradientFlow_in_chart c hci
    (morseChartGradientField c) z (T := Ioo a b) (fun t ht => ⟨(hDomain t ht).1, rfl⟩) 0 h₀
  have hB' := hB.hasMFDerivAt (isOpen_Ioo.mem_nhds h₀)
  change HasMFDerivAt R (J D) (fun t => A.flow (x, t)) 0
    ((1 : ℝ →L[ℝ] ℝ).smulRight (A.field (A.flow (x, 0)))) at hA
  rw [A.flow_zero] at hA
  change HasMFDerivAt R (J D) (c.symm ∘ γ) 0
    ((1 : ℝ →L[ℝ] ℝ).smulRight (morseChartGradientField c (c.symm (γ 0)))) at hB'
  have hZero : γ 0 = z := quadraticMorseGradientFlow_zero z
  rw [hZero, hcz] at hB'
  have hDer := hA.mfderiv.symm.trans (hAgree.mfderiv_eq.trans hB'.mfderiv)
  have hValue := congrArg (fun L : ℝ →L[ℝ] D => L 1) hDer
  change (1 : ℝ) • A.field x = (1 : ℝ) • morseChartGradientField c x at hValue
  simpa only [one_smul] using hValue

/-- Pushing forward a model field gives the same quadratic
gradient in the transported Morse chart. -/
theorem morseChartGradientField_transport
    (P : OpenPartialHomeomorph M N) (c : OpenPartialHomeomorph M (E × V))
    (hP : ContMDiffOn (J D) (J F) ∞ P P.source)
    (hci : ContMDiffOn (J (E × V)) (J D) ∞ c.symm c.target)
    {x : M} (hx : x ∈ P.source) (hxc : x ∈ c.source) :
    morseChartGradientField (F := F) (P.symm.trans c) (P x) =
      openChartPushforwardField (D := D) (E := F) P (morseChartGradientField (F := D) c) (P x) := by
  rw [openChartPushforwardField_apply_source P (morseChartGradientField (F := D) c) hx]
  change mfderiv (J (E × V)) (J F) (P ∘ c.symm) (c (P.symm (P x)))
    (quadraticMorseGradientField (c (P.symm (P x)))) =
      mfderiv (J D) (J F) P x (morseChartGradientField c x)
  rw [P.left_inv hx]
  have hP' := (hP.contMDiffAt (P.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hCi := (hci.contMDiffAt (c.open_target.mem_nhds (c.map_source hxc))).mdifferentiableAt (by simp)
  have hP'' : MDifferentiableAt (J D) (J F) P (c.symm (c x)) := by
    rwa [c.left_inv hxc]
  rw [mfderiv_comp _ hP'' hCi]
  rw [c.left_inv hxc]
  rfl

/-- Transport a quadratic chart and its field agreement through the
same smooth open piece. The transported neighborhood is the image of
the original open neighborhood. -/
theorem transported_quadraticMorseChart_matching_field
    (f : M → ℝ) (g : N → ℝ)
    (P : OpenPartialHomeomorph M N) (c : OpenPartialHomeomorph M (E × V))
    (hP : ContMDiffOn (J D) (J F) ∞ P P.source)
    (hPi : ContMDiffOn (J F) (J D) ∞ P.symm P.target)
    (hc : ContMDiffOn (J D) (J (E × V)) ∞ c c.source)
    (hci : ContMDiffOn (J (E × V)) (J D) ∞ c.symm c.target)
    {p : M} {k : ℝ} (h₀ : c p = 0)
    (hHeight : ∀ x ∈ P.source, g (P x) = k + f x)
    (hQuadratic : ∀ x ∈ c.source, f x = f p + quadraticMorseFunction (c x))
    (W : ∀ x : N, TangentSpace (J F) x)
    {U : Set M} (hU : IsOpen U) (hpU : p ∈ U)
    (hUS : U ⊆ P.source) (hUC : U ⊆ c.source)
    (hMatch : ∀ x ∈ U, W (P x) = openChartPushforwardField (D := D) (E := F) P
      (morseChartGradientField (F := D) c) (P x)) :
    let K := P.symm.trans c
    ContMDiffOn (J F) (J (E × V)) ∞ K K.source ∧
    ContMDiffOn (J (E × V)) (J F) ∞ K.symm K.target ∧ K (P p) = 0 ∧
    (∀ y ∈ K.source, g y = g (P p) + quadraticMorseFunction (K y)) ∧
    IsOpen (P '' U) ∧ P p ∈ P '' U ∧ P '' U ⊆ K.source ∧
    ∀ y ∈ P '' U, W y = morseChartGradientField (F := F) K y := by
  let K := P.symm.trans c
  have hK : ContMDiffOn (J F) (J (E × V)) ∞ K K.source :=
    hc.comp (hPi.mono inter_subset_left) (fun _ hy => hy.2)
  have hKi : ContMDiffOn (J (E × V)) (J F) ∞ K.symm K.target :=
    hP.comp (hci.mono inter_subset_left) (fun _ hy => hy.2)
  have hK₀ : K (P p) = 0 := by
    change c (P.symm (P p)) = 0
    rwa [P.left_inv (hUS hpU)]
  refine ⟨hK, hKi, hK₀, ?_, P.isOpen_image_of_subset_source hU hUS, mem_image_of_mem P hpU, ?_, ?_⟩
  · intro y hy
    have hyP : y ∈ P.target := hy.1
    have hyC : P.symm y ∈ c.source := hy.2
    have hHeight' := hHeight (P.symm y) (P.map_target hyP)
    rw [P.right_inv hyP, hQuadratic _ hyC, ← add_assoc, ← hHeight p (hUS hpU)] at hHeight'
    exact hHeight'
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨P.map_source (hUS hx), ?_⟩
    change P.symm (P x) ∈ c.source
    rw [P.left_inv (hUS hx)]
    exact hUC hx
  · rintro _ ⟨x, hx, rfl⟩
    exact (hMatch x hx).trans (morseChartGradientField_transport P c hP hci (hUS hx) (hUC hx)).symm

end

end Uniruledness.AbelianCover
