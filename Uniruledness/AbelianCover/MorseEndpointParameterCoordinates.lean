import Uniruledness.AbelianCover.ConnectingOrbitParameterCharts
import Uniruledness.AbelianCover.MorseAxisRegularHeightCoordinates

/-! Reparametrize a critical-point chart by the smooth
compact orbit parameter while retaining its transverse
quadratic coordinates. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {V F D M : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M]

private abbrev Model (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := 𝓘(ℝ, Z)
private abbrev J := Model (ℝ × V)
private abbrev Jp := (Model ℝ).prod (Model V)

/-- The identity identifies the product model with the
normed-space model for height and transverse coordinates. -/
theorem contMDiff_height_product_to_normed_id :
    ContMDiff (Jp (V := V)) (J (V := V)) ∞ (id : ℝ × V → ℝ × V) := by
  let A : ℝ →L[ℝ] (ℝ × V) := ContinuousLinearMap.inl ℝ ℝ V
  let B : V →L[ℝ] (ℝ × V) := ContinuousLinearMap.inr ℝ ℝ V
  have hA : ContMDiff (Jp (V := V)) (J (V := V)) ∞ (fun z : ℝ × V => A z.1) :=
    A.contDiff.contMDiff.comp contMDiff_fst
  have hB : ContMDiff (Jp (V := V)) (J (V := V)) ∞ (fun z : ℝ × V => B z.2) :=
    B.contDiff.contMDiff.comp contMDiff_snd
  have he : (fun z : ℝ × V => A z.1 + B z.2) = id := by
    funext z
    change (z.1 + 0, 0 + z.2) = z
    simp
  exact he ▸ hA.add hB

/-- The identity identifies the normed-space model with the
product model for height and transverse coordinates. -/
theorem contMDiff_height_normed_to_product_id :
    ContMDiff (J (V := V)) (Jp (V := V)) ∞ (id : ℝ × V → ℝ × V) :=
  contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff

set_option maxHeartbeats 4200000 in
/-- An axis-split endpoint chart can use the compact
longitudinal parameter. Its height is the same longitudinal
profile plus the transverse quadratic form. -/
theorem exists_morse_endpoint_parameter_coordinates
    (f : M → ℝ) (c : OpenPartialHomeomorph M F)
    (hc : ContMDiffOn (Model D) (Model F) ∞ c c.source)
    (hci : ContMDiffOn (Model F) (Model D) ∞ c.symm c.target)
    (L : (ℝ × V) ≃L[ℝ] F) (P : OpenPartialHomeomorph ℝ ℝ)
    (hP : ContDiffOn ℝ ∞ P P.source) (hPi : ContDiffOn ℝ ∞ P.symm P.target)
    (Q : V → ℝ) (H : ℝ → ℝ) (a k : ℝ)
    (hProfile : ∀ s ∈ P.source, H s = a + k * (P s) ^ 2)
    (hHeight : ∀ z : ℝ × V, L z ∈ c.target → f (c.symm (L z)) = a + k * z.1 ^ 2 + Q z.2) :
    ∃ T : OpenPartialHomeomorph (ℝ × V) M,
      T.source = {z | z.1 ∈ P.source ∧ L (P z.1, z.2) ∈ c.target} ∧
      ContMDiffOn (J (V := V)) (Model D) ∞ T T.source ∧
      ContMDiffOn (Model D) (J (V := V)) ∞ T.symm T.target ∧
      (∀ z, T z = c.symm (L (P z.1, z.2))) ∧
      ∀ z ∈ T.source, f (T z) = H z.1 + Q z.2 := by
  let P' := P.prod (OpenPartialHomeomorph.refl V)
  let L' := L.toHomeomorph.toOpenPartialHomeomorph
  let T := P'.trans (L'.trans c.symm)
  have hFst : MapsTo Prod.fst P'.source P.source := fun _ hz => hz.1
  have hFsti : MapsTo Prod.fst P'.target P.target := fun _ hz => hz.1
  have hP' : ContDiffOn ℝ ∞ P' P'.source :=
    (hP.comp contDiff_fst.contDiffOn hFst).prodMk contDiff_snd.contDiffOn
  have hPi' : ContDiffOn ℝ ∞ P'.symm P'.target :=
    (hPi.comp contDiff_fst.contDiffOn hFsti).prodMk contDiff_snd.contDiffOn
  have hL : ContMDiff (J (V := V)) (Model F) ∞ L := L.toContinuousLinearMap.contDiff.contMDiff
  have hLi : ContMDiff (Model F) (J (V := V)) ∞ L.symm :=
    L.symm.toContinuousLinearMap.contDiff.contMDiff
  have hX : ContMDiffOn (J (V := V)) (Model D) ∞ (L'.trans c.symm) (L'.trans c.symm).source :=
    hci.comp hL.contMDiffOn inter_subset_right
  have hXi : ContMDiffOn (Model D) (J (V := V)) ∞ (L'.trans c.symm).symm (L'.trans c.symm).target :=
    hLi.comp_contMDiffOn (hc.mono inter_subset_left)
  have hT : ContMDiffOn (J (V := V)) (Model D) ∞ T T.source :=
    hX.comp (hP'.contMDiffOn.mono inter_subset_left) inter_subset_right
  have hTi : ContMDiffOn (Model D) (J (V := V)) ∞ T.symm T.target :=
    hPi'.contMDiffOn.comp (hXi.mono inter_subset_left) inter_subset_right
  have hSrc : T.source = {z | z.1 ∈ P.source ∧ L (P z.1, z.2) ∈ c.target} := by
    ext z
    exact ⟨fun hz => ⟨hz.1.1, hz.2.2⟩, fun hz => ⟨⟨hz.1, mem_univ _⟩, mem_univ _, hz.2⟩⟩
  refine ⟨T, hSrc, hT, hTi, fun _ => rfl, ?_⟩
  intro z hz
  have hzC : z ∈ {w | w.1 ∈ P.source ∧ L (P w.1, w.2) ∈ c.target} := hSrc ▸ hz
  change f (c.symm (L (P z.1, z.2))) = H z.1 + Q z.2
  rw [hHeight _ hzC.2, hProfile _ hzC.1]

end

end Uniruledness.AbelianCover
