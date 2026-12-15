import Uniruledness.AbelianCover.CoordinateSmoothMorseLemma
import Uniruledness.AbelianCover.MorseSpectralCoordinates
import Uniruledness.AbelianCover.QuadraticMorseSurgery

/-! Smooth Morse coordinates in the descending and ascending Euclidean factors. -/

namespace Uniruledness.AbelianCover

open Matrix Metric Set
open scoped ContDiff Manifold Matrix.Norms.Operator

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev MorseSplit (negative : I → Prop) [DecidablePred negative] :=
  EuclideanSpace ℝ {i // negative i} × EuclideanSpace ℝ {i // ¬ negative i}

private def morseCoordinateSplit (negative : I → Prop) [DecidablePred negative] :
    (I → ℝ) ≃L[ℝ] MorseSplit negative :=
  ((LinearEquiv.piCongrLeft ℝ (fun _ : I => ℝ) (Equiv.sumCompl negative)).symm.trans
    ((LinearEquiv.sumPiEquivProdPi ℝ {i // negative i} {i // ¬ negative i} (fun _ => ℝ)).trans
      (LinearEquiv.prodCongr
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : {i // negative i} => ℝ)).symm.toLinearEquiv
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : {i // ¬ negative i} => ℝ)).symm.toLinearEquiv))).toContinuousLinearEquiv

omit [DecidableEq I] in

private theorem morseCoordinateSplit_quadratic (negative : I → Prop) [DecidablePred negative]
    (x : I → ℝ) :
    quadraticMorseFunction (morseCoordinateSplit negative x) =
      ∑ i, if negative i then -(x i ^ 2) else x i ^ 2 := by
  let z := morseCoordinateSplit negative x
  change ‖z.2‖ ^ 2 - ‖z.1‖ ^ 2 = _
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have h1 (i : {i // negative i}) : z.1 i = x i := rfl
  have h2 (i : {i // ¬ negative i}) : z.2 i = x i := rfl
  simp only [h1, h2]
  rw [← Fintype.sum_subtype_add_sum_subtype negative (fun i => if negative i then -(x i ^ 2) else x i ^ 2)]
  have hNeg : (∑ i : {i // negative i}, if negative i.1 then -(x i.1 ^ 2) else x i.1 ^ 2) =
      ∑ i : {i // negative i}, -(x i.1 ^ 2) :=
    Finset.sum_congr rfl fun i _ => ite_eq_left i.2
  have hPos : (∑ i : {i // ¬ negative i}, if negative i.1 then -(x i.1 ^ 2) else x i.1 ^ 2) =
      ∑ i : {i // ¬ negative i}, x i.1 ^ 2 :=
    Finset.sum_congr rfl fun i _ => ite_eq_right i.2
  rw [hNeg, hPos, Finset.sum_neg_distrib]
  ring

set_option maxHeartbeats 3300000 in
/-- A smooth function near a nondegenerate critical point has a
coordinate chart in which its height above the critical value is the
squared ascending radius minus the squared descending radius. -/
theorem exists_smoothMorseNormalForm_with_signature (f : (I → ℝ) → ℝ) {r : ℝ} (hr : 0 < r)
    (hf : ContDiffOn ℝ ∞ f (ball 0 r)) (hCrit : fderiv ℝ f 0 = 0)
    (hNondegenerate : IsUnit (morseHessianMatrix f 0).det) :
    ∃ hQ : (morseTaylorMatrix f 0).IsSymm,
      let negative := morseNegativeEigenvalue (morseTaylorMatrix f 0) hQ
      ∃ e : OpenPartialHomeomorph (I → ℝ) (MorseSplit negative),
      0 ∈ e.source ∧ e 0 = 0 ∧ e.source ⊆ ball 0 r ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ x ∈ e.source, f x = f 0 + quadraticMorseFunction (e x) := by
  let Q := morseTaylorMatrix f 0
  have hQ : Q.IsSymm := morseTaylorMatrix_isSymm hf (mem_ball_self hr)
  have hDet : IsUnit Q.det := by
    change IsUnit (morseTaylorMatrix f 0).det
    rw [morseTaylorMatrix_zero, Matrix.det_smul]
    exact ((isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ)⁻¹ ≠ 0)).pow _).mul hNondegenerate
  obtain ⟨L, hL⟩ := exists_morseSpectralCoordinates_with_signature Q hQ hDet
  let negative := morseNegativeEigenvalue Q hQ
  obtain ⟨e, he, he₀, hSub, _, hSm, hInv, hEq⟩ := exists_coordinateSmoothMorseChart f hr hf hCrit hNondegenerate
  let A := L.trans (morseCoordinateSplit negative)
  let D := e.transHomeomorph A.toHomeomorph
  refine ⟨hQ, D, he, ?_, hSub, ?_, ?_, ?_⟩
  · change A (e 0) = 0
    rw [he₀, map_zero]
  · exact A.contDiff.comp_contDiffOn hSm
  · exact hInv.comp A.symm.contDiff.contDiffOn (fun _ h => h)
  · intro x hx
    change f x = f 0 + quadraticMorseFunction (morseCoordinateSplit negative (L (e x)))
    rw [morseCoordinateSplit_quadratic, ← hL]
    exact hEq x hx

/-- The smooth Morse normal form with some splitting into negative and
positive directions. -/
theorem exists_smoothMorseNormalForm (f : (I → ℝ) → ℝ) {r : ℝ} (hr : 0 < r)
    (hf : ContDiffOn ℝ ∞ f (ball 0 r)) (hCrit : fderiv ℝ f 0 = 0)
    (hNondegenerate : IsUnit (morseHessianMatrix f 0).det) :
    ∃ (negative : I → Prop) (_ : DecidablePred negative)
      (e : OpenPartialHomeomorph (I → ℝ) (MorseSplit negative)),
      0 ∈ e.source ∧ e 0 = 0 ∧ e.source ⊆ ball 0 r ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ x ∈ e.source, f x = f 0 + quadraticMorseFunction (e x) := by
  obtain ⟨hQ, e, he, hE₀, hSub, hSm, hInv, hEq⟩ :=
    exists_smoothMorseNormalForm_with_signature f hr hf hCrit hNondegenerate
  exact ⟨morseNegativeEigenvalue _ hQ, morseNegativeEigenvalue_decidable _ hQ,
    e, he, hE₀, hSub, hSm, hInv, hEq⟩

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

/-- The local expression of a function in the preferred manifold chart,
translated so that the base point has coordinate zero. -/
def centeredMorseCoordinateFunction (f : M → ℝ) (p : M) (z : I → ℝ) : ℝ :=
  f ((chartAt (I → ℝ) p).symm (z + chartAt (I → ℝ) p p))

set_option maxHeartbeats 3900000 in
/-- The smooth Morse normal form on a manifold, with nondegeneracy
read in its centered preferred chart. -/
theorem exists_manifoldSmoothMorseNormalForm_with_signature (f : M → ℝ) (p : M)
    (hf : ContMDiff 𝓘(ℝ, I → ℝ) 𝓘(ℝ, ℝ) ∞ f)
    (hCrit : mfderiv 𝓘(ℝ, I → ℝ) 𝓘(ℝ, ℝ) f p = 0)
    (hNondegenerate : IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f p) 0).det) :
    let Q := morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f p) 0
    ∃ hQ : Q.IsSymm,
      let negative := morseNegativeEigenvalue Q hQ
      ∃ e : OpenPartialHomeomorph M (MorseSplit negative),
      p ∈ e.source ∧ e p = 0 ∧
      ContMDiffOn 𝓘(ℝ, I → ℝ) 𝓘(ℝ, MorseSplit negative) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, MorseSplit negative) 𝓘(ℝ, I → ℝ) ∞ e.symm e.target ∧
      ∀ y ∈ e.source, f y = f p + quadraticMorseFunction (e y) := by
  let c := chartAt (I → ℝ) p
  let a := c p
  let T : (I → ℝ) ≃ₜ (I → ℝ) :=
    { toFun := fun z => z - a
      invFun := fun z => z + a
      left_inv := fun z => sub_add_cancel z a
      right_inv := fun z => add_sub_cancel_right z a
      continuous_toFun := continuous_id.sub continuous_const
      continuous_invFun := continuous_id.add continuous_const }
  let C := c.transHomeomorph T
  have hp : p ∈ C.source := mem_chart_source _ _
  have hC₀ : C p = 0 := sub_self a
  have hT₀ : (0 : I → ℝ) ∈ C.target := hC₀ ▸ C.map_source hp
  have hCinv₀ : C.symm 0 = p := (congrArg C.symm hC₀).symm.trans (C.left_inv hp)
  have hT : ContDiff ℝ ∞ (T : (I → ℝ) → I → ℝ) := contDiff_id.sub contDiff_const
  have hTi : ContDiff ℝ ∞ (T.symm : (I → ℝ) → I → ℝ) := contDiff_id.add contDiff_const
  have hC : ContMDiffOn 𝓘(ℝ, I → ℝ) 𝓘(ℝ, I → ℝ) ∞ C C.source :=
    hT.contMDiff.comp_contMDiffOn contMDiffOn_chart
  have hCi : ContMDiffOn 𝓘(ℝ, I → ℝ) 𝓘(ℝ, I → ℝ) ∞ C.symm C.target :=
    contMDiffOn_chart_symm.comp hTi.contMDiff.contMDiffOn (fun _ h => h)
  obtain ⟨r, hr, hrC⟩ := Metric.isOpen_iff.mp C.open_target 0 hT₀
  let F := centeredMorseCoordinateFunction (I := I) f p
  have hF₀ : F 0 = f p := congrArg f hCinv₀
  have hF : ContDiffOn ℝ ∞ F (ball 0 r) :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (hCi.mono hrC))
  have hFCrit : fderiv ℝ F 0 = 0 := by
    have hD := (hCi.contMDiffAt (C.open_target.mem_nhds hT₀)).mdifferentiableAt (by simp)
    have hFD : MDifferentiableAt 𝓘(ℝ, I → ℝ) 𝓘(ℝ, ℝ) f (C.symm 0) :=
      (hf _).mdifferentiableAt (by simp)
    let K : (I → ℝ) →L[ℝ] (I → ℝ) := mfderiv 𝓘(ℝ, I → ℝ) 𝓘(ℝ, I → ℝ) C.symm 0
    have h := mfderiv_comp 0 hFD hD
    change mfderiv 𝓘(ℝ, I → ℝ) 𝓘(ℝ, ℝ) F 0 =
      (mfderiv 𝓘(ℝ, I → ℝ) 𝓘(ℝ, ℝ) f (C.symm 0) : (I → ℝ) →L[ℝ] ℝ).comp K at h
    have hZero : (mfderiv 𝓘(ℝ, I → ℝ) 𝓘(ℝ, ℝ) f (C.symm 0) : (I → ℝ) →L[ℝ] ℝ) = 0 := by
      rw [hCinv₀]
      exact hCrit
    rw [hZero] at h
    exact (mfderiv_eq_fderiv (f := F) (x := (0 : I → ℝ))).symm.trans
      (h.trans (ContinuousLinearMap.zero_comp K))
  obtain ⟨hQ, e, he, he₀, hEball, hEs, hEi, hEq⟩ :=
    exists_smoothMorseNormalForm_with_signature F hr hF hFCrit hNondegenerate
  let D := C.trans e
  have hSource : C p ∈ e.source := by rw [hC₀]; exact he
  refine ⟨hQ, D, ⟨hp, hSource⟩, ?_, ?_, ?_, ?_⟩
  · change e (C p) = 0
    rw [hC₀, he₀]
  · exact hEs.contMDiffOn.comp (hC.mono inter_subset_left) (fun _ h => h.2)
  · exact hCi.comp (hEi.contMDiffOn.mono inter_subset_left) (fun _ h => h.2)
  · intro y hy
    have h := hEq (C y) hy.2
    change f (C.symm (C y)) = F 0 + quadraticMorseFunction (D y) at h
    rwa [C.left_inv hy.1, hF₀] at h

/-- The manifold Morse normal form with some splitting into negative and
positive directions. -/
theorem exists_manifoldSmoothMorseNormalForm (f : M → ℝ) (p : M)
    (hf : ContMDiff 𝓘(ℝ, I → ℝ) 𝓘(ℝ, ℝ) ∞ f)
    (hCrit : mfderiv 𝓘(ℝ, I → ℝ) 𝓘(ℝ, ℝ) f p = 0)
    (hNondegenerate : IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f p) 0).det) :
    ∃ (negative : I → Prop) (_ : DecidablePred negative)
      (e : OpenPartialHomeomorph M (MorseSplit negative)),
      p ∈ e.source ∧ e p = 0 ∧
      ContMDiffOn 𝓘(ℝ, I → ℝ) 𝓘(ℝ, MorseSplit negative) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, MorseSplit negative) 𝓘(ℝ, I → ℝ) ∞ e.symm e.target ∧
      ∀ y ∈ e.source, f y = f p + quadraticMorseFunction (e y) := by
  obtain ⟨hQ, e, hp, hE₀, hSm, hInv, hEq⟩ :=
    exists_manifoldSmoothMorseNormalForm_with_signature f p hf hCrit hNondegenerate
  exact ⟨morseNegativeEigenvalue _ hQ, morseNegativeEigenvalue_decidable _ hQ, e, hp, hE₀, hSm, hInv, hEq⟩

end Manifold

end

end Uniruledness.AbelianCover
