import Uniruledness.AbelianCover.EmbeddedDualSphereGluing
import Uniruledness.AbelianCover.ComplexRoundSphereCharts
import Uniruledness.AbelianCover.LocalDiffeomorphImmersionTransfer

/-! The glued dual sphere is a smooth immersed closed embedding
of the round two-sphere, with its actual cap coordinates fixed near
the unique belt intersection. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev H (n : ℕ) := J (Euc (n + 2))
private abbrev S₂ := sphere (0 : Euc 3) 1
private abbrev Sphere (n : ℕ) := sphere (0 : Euc (n + 1)) 1

local instance roundDualDimension : Fact (finrank ℝ (Euc 3) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩

private def scaleComplexDiffeomorph (r : ℝ) (hr : r ≠ 0) : ℂ ≃ₘ^∞⟮J ℂ, J ℂ⟯ ℂ :=
  { toFun := fun z => r • z
    invFun := fun z => r⁻¹ • z
    left_inv := fun z => by change r⁻¹ • r • z = z; rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
    right_inv := fun z => by change r • r⁻¹ • z = z; rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
    contMDiff_toFun := ((contDiff_const (c := r)).smul contDiff_id).contMDiff
    contMDiff_invFun := ((contDiff_const (c := r⁻¹)).smul contDiff_id).contMDiff }

variable {M Y ι : Type} [Finite ι] [TopologicalSpace M] [TopologicalSpace Y]
  {n : ℕ} [ChartedSpace (Euc (n + 2)) M] [ChartedSpace (Euc (n + 2)) Y]
  {A : ι → FramedInteriorCircleTube (H n) M (n + 1)}
  {a b : ℝ} {ρ : ι → M → ℝ} {hρ : ∀ i, Continuous (ρ i)}

namespace FramedCircleFamilySurgeryCover

set_option maxHeartbeats 16000000 in
set_option synthInstance.maxHeartbeats 750000 in
/-- Interpret the two compatible affine formulas of a glued
marked sphere in the native round-sphere manifold. -/
theorem exists_smooth_round_dual_sphere_of_glued_mark
    [T2Space Y] [IsManifold (H n) ∞ Y]
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (hb : 0 < b) (i : ι) (q : Sphere n) {r : ℝ} (hr : 0 < r) (hrb : r < b)
    (G : C(OnePoint ℂ, Y)) (hGEmb : IsClosedEmbedding G)
    (g : ℂ → Y) (hg : ContMDiffOn (J ℂ) (H n) ∞ g (closedBall 0 3))
    (hImm : ∀ z ∈ closedBall 0 3, Injective (mfderiv (J ℂ) (H n) g z))
    (hLeft : ∀ z : ℂ, ∀ h : ‖z‖ < 5 / 4,
      G (z : OnePoint ℂ) = S.capNormalDisk i q
          ⟨(r / (5 / 2) : ℝ) • z, mem_ball_zero_iff.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr (by norm_num : 0 < (5 / 2 : ℝ)))]
            exact (show r / (5 / 2 : ℝ) * ‖z‖ < r by nlinarith [hr]).trans hrb)⟩)
    (hRight : ∀ z : ℂ, ‖z‖ < 1 → G (complexSphereInverseAffineChart z) = g ((5 / 2 : ℝ) • z))
    (hZero : G ((0 : ℂ) : OnePoint ℂ) = S.beltSphere hb i q)
    (hUnique : ∀ j z v, G z = S.beltSphere hb j v →
      j = i ∧ z = ((0 : ℂ) : OnePoint ℂ) ∧ v = q) :
    ∃ (F : C(S₂, Y)) (p : S₂),
      ContMDiff (𝓡 2) (H n) ∞ F ∧ IsClosedEmbedding F ∧
      (∀ z, Injective (mfderiv (𝓡 2) (H n) F z)) ∧
      (let E := complexRoundSphereHomeomorph p (complexSphereHyperplaneCoordinates p)
       F (E ((0 : ℂ) : OnePoint ℂ)) = S.beltSphere hb i q ∧
       (∀ z : ℂ, ∀ h : ‖z‖ < 5 / 4,
        F (E (z : OnePoint ℂ)) = S.capNormalDisk i q
          ⟨(r / (5 / 2) : ℝ) • z, mem_ball_zero_iff.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr (by norm_num : 0 < (5 / 2 : ℝ)))]
            exact (show r / (5 / 2 : ℝ) * ‖z‖ < r by nlinarith [hr]).trans hrb)⟩) ∧
       (∀ j z v, F z = S.beltSphere hb j v →
        j = i ∧ z = E ((0 : ℂ) : OnePoint ℂ) ∧ v = q) ∧
       ∀ z : OnePoint ℂ, F (E z) = G z) := by
  let p : S₂ := ⟨EuclideanSpace.single (0 : Fin 3) 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  let L := complexSphereHyperplaneCoordinates p
  let E := complexRoundSphereHomeomorph p L
  let F : C(S₂, Y) := ⟨G ∘ E.symm, G.continuous.comp E.symm.continuous⟩
  let A₀ (z : ℂ) := E (z : OnePoint ℂ)
  let A₁ (z : ℂ) := E (complexSphereInverseAffineChart z)
  have hA₀ : IsLocalDiffeomorph (J ℂ) (𝓡 2) ∞ A₀ :=
    complexRoundSphereHomeomorph_affine_localDiffeomorph p L
  have hA₁ : IsLocalDiffeomorph (J ℂ) (𝓡 2) ∞ A₁ :=
    complexRoundSphereHomeomorph_inverseAffine_localDiffeomorph p L
  have hFA₀ (z : ℂ) : F (A₀ z) = G (z : OnePoint ℂ) := by change G (E.symm (E _)) = _; rw [E.symm_apply_apply]
  have hFA₁ (z : ℂ) : F (A₁ z) = G (complexSphereInverseAffineChart z) := by
    change G (E.symm (E _)) = _; rw [E.symm_apply_apply]
  let c : ℝ := r / (5 / 2)
  have hc : 0 < c := div_pos hr (by norm_num)
  have hcBound (z : ℂ) (hz : ‖z‖ < 5 / 4) : ‖c • z‖ < b := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    exact (show c * ‖z‖ < r by dsimp [c]; nlinarith [hr]).trans hrb
  let D₀ := scaleComplexDiffeomorph c hc.ne'
  let X := circleSurgeryComplexDisk b
  let O : Opens ℂ := ⟨D₀ ⁻¹' X, X.isOpen.preimage D₀.continuous⟩
  let P := diffeomorphRestrictOpens D₀ O X (fun _ => Iff.rfl)
  let k := S.capNormalDisk i q
  obtain ⟨hk, hkImm⟩ := S.capNormalDisk_smooth_immersion i q
  have hInner (z : ℂ) (hz : ‖z‖ < 5 / 4) :
      ContMDiffAt (𝓡 2) (H n) ∞ F (A₀ z) ∧
      Injective (mfderiv (𝓡 2) (H n) F (A₀ z)) := by
    let y : O := ⟨z, mem_ball_zero_iff.mpr (hcBound z hz)⟩
    have hKSm := hk.comp P.contMDiff
    have hKImm : Injective (mfderiv (J ℂ) (H n) (k ∘ P) y) := by
      obtain ⟨T, hT⟩ := (P.isLocalDiffeomorph y).isInvertible_mfderiv (by simp)
      rw [mfderiv_comp y ((hk (P y)).mdifferentiableAt (by simp))
        ((P.contMDiff y).mdifferentiableAt (by simp)), ← hT]
      exact (hkImm (P y)).comp T.injective
    have hNear : (F ∘ A₀) ∘ (Subtype.val : O → ℂ) =ᶠ[𝓝 y] k ∘ P := by
      have hOpen : IsOpen {w : O | ‖w.val‖ < 5 / 4} :=
        isOpen_lt continuous_subtype_val.norm continuous_const
      filter_upwards [hOpen.eventually_mem (show y ∈ _ from hz)] with w hw
      change F (A₀ w.val) = k (P w)
      rw [hFA₀]
      exact hLeft w.val hw
    have hSm' := (hKSm y).congr_of_eventuallyEq hNear
    have hImm' : Injective (mfderiv (J ℂ) (H n) ((F ∘ A₀) ∘ (Subtype.val : O → ℂ)) y) := by
      rw [hNear.mfderiv_eq]
      exact hKImm
    obtain ⟨hSm, hI⟩ := smooth_immersionAt_of_comp_localDiffeomorph
      ((isLocalDiffeomorph_opensInclusion (I := J ℂ) O) y) hSm' hImm'
    exact smooth_immersionAt_of_comp_localDiffeomorph (hA₀ z) hSm hI
  let D₁ := scaleComplexDiffeomorph (5 / 2) (by norm_num)
  have hOuter (z : ℂ) (hz : ‖z‖ < 1) :
      ContMDiffAt (𝓡 2) (H n) ∞ F (A₁ z) ∧
      Injective (mfderiv (𝓡 2) (H n) F (A₁ z)) := by
    have hzK : D₁ z ∈ ball (0 : ℂ) 3 := by
      apply mem_ball_zero_iff.mpr
      change ‖(5 / 2 : ℝ) • z‖ < 3
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]
      linarith
    have hgz : ContMDiffAt (J ℂ) (H n) ∞ g (D₁ z) :=
      ((hg.mono ball_subset_closedBall) (D₁ z) hzK).contMDiffAt (isOpen_ball.mem_nhds hzK)
    have hSm := hgz.comp z (D₁.contMDiff z)
    have hImm' : Injective (mfderiv (J ℂ) (H n) (g ∘ D₁) z) := by
      obtain ⟨T, hT⟩ := (D₁.isLocalDiffeomorph z).isInvertible_mfderiv (by simp)
      rw [mfderiv_comp z (hgz.mdifferentiableAt (by simp))
        ((D₁.contMDiff z).mdifferentiableAt (by simp)), ← hT]
      exact (hImm (D₁ z) (ball_subset_closedBall hzK)).comp T.injective
    have hNear : F ∘ A₁ =ᶠ[𝓝 z] g ∘ D₁ := by
      filter_upwards [isOpen_ball.eventually_mem (mem_ball_zero_iff.mpr hz)] with w hw
      change F (A₁ w) = g ((5 / 2 : ℝ) • w)
      rw [hFA₁]
      exact hRight w (mem_ball_zero_iff.mp hw)
    have hI : Injective (mfderiv (J ℂ) (H n) (F ∘ A₁) z) := by
      rw [hNear.mfderiv_eq]
      exact hImm'
    exact smooth_immersionAt_of_comp_localDiffeomorph (hA₁ z) (hSm.congr_of_eventuallyEq hNear) hI
  have hEvery (x : S₂) : ContMDiffAt (𝓡 2) (H n) ∞ F x ∧
      Injective (mfderiv (𝓡 2) (H n) F x) := by
    obtain ⟨z, rfl⟩ := E.surjective x
    induction z using OnePoint.rec with
    | infty =>
      have he : A₁ 0 = E OnePoint.infty := by simp [A₁]
      rw [← he]
      exact hOuter 0 (by norm_num)
    | coe z =>
      by_cases hz : ‖z‖ < 5 / 4
      · exact hInner z hz
      have hz₀ : z ≠ 0 := by intro he; norm_num [he] at hz
      have hInv : ‖z⁻¹‖ < 1 := by
        rw [norm_inv, inv_lt_one₀ (norm_pos_iff.mpr hz₀)]
        exact (show (1 : ℝ) < 5 / 4 by norm_num).trans_le (le_of_not_gt hz)
      have he : A₁ z⁻¹ = A₀ z := by
        change E (complexSphereInverseAffineChart z⁻¹) = E (z : OnePoint ℂ)
        rw [complexSphereInverseAffineChart_apply, ite_eq_right (inv_ne_zero hz₀), inv_inv]
      rw [← show A₀ z = E (z : OnePoint ℂ) from rfl, ← he]
      exact hOuter z⁻¹ hInv
  refine ⟨F, p, (fun x => (hEvery x).1), F.continuous.isClosedEmbedding
    (hGEmb.injective.comp E.symm.injective), (fun x => (hEvery x).2), ?_⟩
  refine ⟨hFA₀ 0 |>.trans hZero, fun z hz => (hFA₀ z).trans (hLeft z hz), ?_, ?_⟩
  · intro j z v hz
    obtain ⟨hj, hZ, hv⟩ := hUnique j (E.symm z) v hz
    exact ⟨hj, E.symm.injective (hZ.trans (E.symm_apply_apply _).symm), hv⟩
  · intro z
    change G (E.symm (E z)) = G z
    rw [E.symm_apply_apply]

set_option maxHeartbeats 16000000 in
set_option synthInstance.maxHeartbeats 750000 in
/-- For a simply connected common exterior, the marked belt has a
smooth embedded dual two-sphere. This sphere has a unique intersection
with the family of belts, and in an ordinary affine coordinate
near that point its embedding is exactly the complex cap plane. -/
theorem exists_smooth_round_dual_sphere
    [T2Space Y] [CompactSpace Y] [Nonempty Y] [IsManifold (H n) ∞ Y]
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (hn : 3 ≤ n) (ha : 0 < a) (hab : a < b) (hRad : ∀ i, b < (A i).radius)
    (hDisj : Pairwise (fun i j => Disjoint (A i).tube.target (A j).tube.target))
    (hRadius : ∀ i p v, ‖v‖ ≤ b → ρ i ((A i).tube (p, v)) = ‖v‖)
    (hOff : ∀ i, EqOn (ρ i) (fun _ => b) (A i).tube.targetᶜ)
    (hSC : SimplyConnectedSpace (circleFamilySurgeryExterior a hρ))
    (i : ι) (q : Sphere n) {r : ℝ} (har : a < r) (hrb : r < b) :
    ∃ (F : C(S₂, Y)) (p : S₂),
      ContMDiff (𝓡 2) (H n) ∞ F ∧ IsClosedEmbedding F ∧
      (∀ z, Injective (mfderiv (𝓡 2) (H n) F z)) ∧
      (let E := complexRoundSphereHomeomorph p (complexSphereHyperplaneCoordinates p)
       F (E ((0 : ℂ) : OnePoint ℂ)) = S.beltSphere (ha.trans hab) i q ∧
       (∀ z : ℂ, ∀ h : ‖z‖ < 5 / 4,
        F (E (z : OnePoint ℂ)) = S.capNormalDisk i q
          ⟨(r / (5 / 2) : ℝ) • z, mem_ball_zero_iff.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (ha.trans har) (by norm_num : 0 < (5 / 2 : ℝ)))]
            exact (show r / (5 / 2 : ℝ) * ‖z‖ < r by nlinarith [ha.trans har]).trans hrb)⟩) ∧
       ∀ j z v, F z = S.beltSphere (ha.trans hab) j v →
        j = i ∧ z = E ((0 : ℂ) : OnePoint ℂ) ∧ v = q) := by
  obtain ⟨F₀, g, hF₀, hg, hEmb, hImm, hEq, hAvoid, hBelt⟩ :=
    S.exists_smooth_embedded_dual_outer_disk hn ha hab hRad hDisj hRadius hOff hSC i q har hrb
  obtain ⟨G, hGEmb, hLeft, hRight, hZero, hUnique⟩ :=
    S.exists_embedded_dual_sphere_of_outer_disk (ha.trans hab) i q (ha.trans har) hrb F₀ hF₀
      g hg hEmb hEq hAvoid hBelt
  obtain ⟨F, p, hSm, hEmbF, hImmF, hZeroF, hLocalF, hUniqueF, _⟩ :=
    S.exists_smooth_round_dual_sphere_of_glued_mark (ha.trans hab) i q (ha.trans har) hrb
      G hGEmb g hg hImm hLeft hRight hZero hUnique
  exact ⟨F, p, hSm, hEmbF, hImmF, hZeroF, hLocalF, hUniqueF⟩

end FramedCircleFamilySurgeryCover

end

end Uniruledness.AbelianCover
