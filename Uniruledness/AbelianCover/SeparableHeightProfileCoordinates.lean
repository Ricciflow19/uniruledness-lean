import Uniruledness.AbelianCover.MorseAxisRegularHeightCoordinates

/-! Rewrite a height chart using a specified regular
longitudinal profile plus the transverse quadratic height. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {V E M : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ
private abbrev J := Model (ℝ × V)

/-- Height varies by a prescribed amount depending smoothly
on the transverse coordinate. -/
def transverseHeightShear (Q : V → ℝ) (hQ : Continuous Q) : (ℝ × V) ≃ₜ (ℝ × V) where
  toFun z := (z.1 + Q z.2, z.2)
  invFun z := (z.1 - Q z.2, z.2)
  left_inv _ := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv _ := Prod.ext (sub_add_cancel _ _) rfl
  continuous_toFun := (continuous_fst.add (hQ.comp continuous_snd)).prodMk continuous_snd
  continuous_invFun := (continuous_fst.sub (hQ.comp continuous_snd)).prodMk continuous_snd

set_option maxHeartbeats 3800000 in
/-- In the regular part of a height tube one can use a
separable height profile which has the same transverse form
as the two critical-point charts. -/
theorem exists_separable_height_profile_coordinates
    (f : M → ℝ) (T : OpenPartialHomeomorph (ℝ × V) M)
    (hT : ContMDiffOn (J (V := V)) (Model E) ∞ T T.source)
    (hTi : ContMDiffOn (Model E) (J (V := V)) ∞ T.symm T.target)
    (hHeight : ∀ z ∈ T.source, f (T z) = z.1)
    (G : OpenPartialHomeomorph ℝ ℝ) (hG : ContDiffOn ℝ ∞ G G.source)
    (hGi : ContDiffOn ℝ ∞ G.symm G.target) (Q : V → ℝ) (hQ : ContDiff ℝ ∞ Q) :
    ∃ S : OpenPartialHomeomorph (ℝ × V) M,
      S.source = {z | z.1 ∈ G.source ∧ (G z.1 + Q z.2, z.2) ∈ T.source} ∧
      ContMDiffOn (J (V := V)) (Model E) ∞ S S.source ∧
      ContMDiffOn (Model E) (J (V := V)) ∞ S.symm S.target ∧
      (∀ z, S z = T (G z.1 + Q z.2, z.2)) ∧
      ∀ z ∈ S.source, f (S z) = G z.1 + Q z.2 := by
  let P := G.prod (OpenPartialHomeomorph.refl V)
  let H := (transverseHeightShear Q hQ.continuous).toOpenPartialHomeomorph
  let S := P.trans (H.trans T)
  have hSend : ContDiff ℝ ∞ (fun z : ℝ × V => (z.1 + Q z.2, z.2)) :=
    (contDiff_fst.add (hQ.comp contDiff_snd)).prodMk contDiff_snd
  have hReceive : ContDiff ℝ ∞ (fun z : ℝ × V => (z.1 - Q z.2, z.2)) :=
    (contDiff_fst.sub (hQ.comp contDiff_snd)).prodMk contDiff_snd
  have hP : ContDiffOn ℝ ∞ P P.source := by
    have hMap : MapsTo Prod.fst P.source G.source := fun _ hz => hz.1
    exact (hG.comp contDiff_fst.contDiffOn hMap).prodMk contDiff_snd.contDiffOn
  have hPi : ContDiffOn ℝ ∞ P.symm P.target := by
    have hMap : MapsTo Prod.fst P.target G.target := fun _ hz => hz.1
    exact (hGi.comp contDiff_fst.contDiffOn hMap).prodMk contDiff_snd.contDiffOn
  have hP' : ContMDiffOn (J (V := V)) (J (V := V)) ∞ P P.source := hP.contMDiffOn
  have hPi' : ContMDiffOn (J (V := V)) (J (V := V)) ∞ P.symm P.target := hPi.contMDiffOn
  have hH : ContMDiff (J (V := V)) (J (V := V)) ∞ H := hSend.contMDiff
  have hHi : ContMDiff (J (V := V)) (J (V := V)) ∞ H.symm := hReceive.contMDiff
  have hST : ContMDiffOn (J (V := V)) (Model E) ∞ S S.source :=
    (hT.comp hH.contMDiffOn inter_subset_right).comp (hP'.mono inter_subset_left) inter_subset_right
  have hSTi : ContMDiffOn (Model E) (J (V := V)) ∞ S.symm S.target :=
    hPi'.comp ((hHi.comp_contMDiffOn (hTi.mono inter_subset_left)).mono inter_subset_left) inter_subset_right
  have hSS : S.source = {z | z.1 ∈ G.source ∧ (G z.1 + Q z.2, z.2) ∈ T.source} := by
    ext z
    refine ⟨fun hz => ⟨hz.1.1, hz.2.2⟩, fun hz => ?_⟩
    exact ⟨⟨hz.1, mem_univ _⟩, mem_univ _, hz.2⟩
  exact ⟨S, hSS, hST, hSTi, fun _ => rfl, fun z hz => hHeight _ hz.2.2⟩

set_option maxHeartbeats 4000000 in
/-- On a regular branch of the longitudinal profile,
rewrite a separable tube as a chart in actual height. -/
theorem exists_height_coordinates_of_separable_profile
    (f : M → ℝ) (T : OpenPartialHomeomorph (ℝ × V) M)
    (hT : ContMDiffOn (J (V := V)) (Model E) ∞ T T.source)
    (hTi : ContMDiffOn (Model E) (J (V := V)) ∞ T.symm T.target)
    (G : OpenPartialHomeomorph ℝ ℝ) (hG : ContDiffOn ℝ ∞ G G.source)
    (hGi : ContDiffOn ℝ ∞ G.symm G.target) (Q : V → ℝ) (hQ : ContDiff ℝ ∞ Q)
    (hHeight : ∀ z ∈ T.source, f (T z) = G z.1 + Q z.2) :
    ∃ S : OpenPartialHomeomorph (ℝ × V) M,
      S.source = {z | z.1 - Q z.2 ∈ G.target ∧ (G.symm (z.1 - Q z.2), z.2) ∈ T.source} ∧
      ContMDiffOn (J (V := V)) (Model E) ∞ S S.source ∧
      ContMDiffOn (Model E) (J (V := V)) ∞ S.symm S.target ∧
      (∀ z, S z = T (G.symm (z.1 - Q z.2), z.2)) ∧
      ∀ z ∈ S.source, f (S z) = z.1 := by
  let P := G.prod (OpenPartialHomeomorph.refl V)
  let H := (transverseHeightShear Q hQ.continuous).toOpenPartialHomeomorph
  let A := H.symm.trans P.symm
  let S := A.trans T
  have hSend : ContDiff ℝ ∞ (fun z : ℝ × V => (z.1 + Q z.2, z.2)) :=
    (contDiff_fst.add (hQ.comp contDiff_snd)).prodMk contDiff_snd
  have hReceive : ContDiff ℝ ∞ (fun z : ℝ × V => (z.1 - Q z.2, z.2)) :=
    (contDiff_fst.sub (hQ.comp contDiff_snd)).prodMk contDiff_snd
  have hP : ContDiffOn ℝ ∞ P P.source := by
    have hMap : MapsTo Prod.fst P.source G.source := fun _ hz => hz.1
    exact (hG.comp contDiff_fst.contDiffOn hMap).prodMk contDiff_snd.contDiffOn
  have hPi : ContDiffOn ℝ ∞ P.symm P.target := by
    have hMap : MapsTo Prod.fst P.target G.target := fun _ hz => hz.1
    exact (hGi.comp contDiff_fst.contDiffOn hMap).prodMk contDiff_snd.contDiffOn
  have hA : ContMDiffOn (J (V := V)) (J (V := V)) ∞ A A.source :=
    hPi.contMDiffOn.comp hReceive.contMDiff.contMDiffOn inter_subset_right
  have hAi : ContMDiffOn (J (V := V)) (J (V := V)) ∞ A.symm A.target :=
    hSend.contMDiff.comp_contMDiffOn (hP.contMDiffOn.mono inter_subset_left)
  have hSS : S.source = {z | z.1 - Q z.2 ∈ G.target ∧ (G.symm (z.1 - Q z.2), z.2) ∈ T.source} := by
    ext z
    exact ⟨fun hz => ⟨hz.1.2.1, hz.2⟩, fun hz => ⟨⟨mem_univ _, hz.1, mem_univ _⟩, hz.2⟩⟩
  refine ⟨S, hSS, hT.comp (hA.mono inter_subset_left) inter_subset_right,
    hAi.comp (hTi.mono inter_subset_left) inter_subset_right, fun _ => rfl, ?_⟩
  intro z hz
  have hz' := hSS ▸ hz
  change f (T (G.symm (z.1 - Q z.2), z.2)) = z.1
  rw [hHeight _ hz'.2, G.right_inv hz'.1, sub_add_cancel]

omit [NormedSpace ℝ V] in
/-- A height chart obtained from a separable profile
recovers the original chart when composed with the forward
height change. -/
theorem height_coordinates_comp_profile
    (T S : OpenPartialHomeomorph (ℝ × V) M)
    (G : OpenPartialHomeomorph ℝ ℝ) (Q : V → ℝ)
    (hS : ∀ z, S z = T (G.symm (z.1 - Q z.2), z.2))
    {z : ℝ × V} (hz : z.1 ∈ G.source) :
    S (G z.1 + Q z.2, z.2) = T z := by
  rw [hS]
  change T (G.symm (G z.1 + Q z.2 - Q z.2), z.2) = T z
  rw [add_sub_cancel_right, G.left_inv hz, Prod.mk.eta]

end

end Uniruledness.AbelianCover
