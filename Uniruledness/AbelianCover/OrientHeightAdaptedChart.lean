import Uniruledness.AbelianCover.PositiveChartComparison
import Uniruledness.AbelianCover.QuadraticMorseOrientationCorrection
import Uniruledness.AbelianCover.ManifoldLocalInverse

/-! Correct the orientation of an adapted height chart while
preserving the height coordinate. -/

namespace Uniruledness.AbelianCover

open Filter Function Module Set Topology
open scoped ContDiff Manifold Topology InnerProductSpace

noncomputable section

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev Slice (d : ℕ) := Fin d → ℝ
private abbrev Height (d : ℕ) := ℝ × Slice d

/-- Reflect one slice coordinate while preserving the height coordinate. -/
theorem exists_height_preserving_orientation_reversal {d : ℕ} (hd : 0 < d) :
    ∃ R : Height d ≃L[ℝ] Height d, R.toLinearMap.det = -1 ∧ ∀ z, (R z).1 = z.1 := by
  let E := EuclideanSpace ℝ (Fin d)
  let L := EuclideanSpace.equiv (Fin d) ℝ
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [E] using hd)
  obtain ⟨A, hA⟩ := exists_linearIsometryEquiv_det_neg_one (V := E)
  let S : Slice d ≃L[ℝ] Slice d := L.symm.trans (A.toContinuousLinearEquiv.trans L)
  have hS : S.toLinearMap.det = -1 := by
    change (L.toLinearEquiv.toLinearMap ∘ₗ A.toLinearMap ∘ₗ L.toLinearEquiv.symm.toLinearMap).det = -1
    rw [LinearMap.det_conj, hA]
  let R := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr S
  refine ⟨R, ?_, fun _ => rfl⟩
  change (LinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) S.toLinearMap).det = -1
  rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, hS]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (J E) ∞ M]
  {d : ℕ}

/-- Orient an adapted chart relative to a reference chart at its
center, then restrict to an open set where the comparison remains
positive. The height coordinate is preserved throughout. -/
theorem exists_positive_height_chart_comparison
    (hd : 0 < d) (f : M → ℝ)
    (c e : OpenPartialHomeomorph M (Height d)) (x : M)
    (hcx : x ∈ c.source) (hex : x ∈ e.source)
    (hc : ContMDiffOn (J E) (J (Height d)) ∞ c c.source)
    (hci : ContMDiffOn (J (Height d)) (J E) ∞ c.symm c.target)
    (he : ContMDiffOn (J E) (J (Height d)) ∞ e e.source)
    (hei : ContMDiffOn (J (Height d)) (J E) ∞ e.symm e.target)
    (hHeight : ∀ x ∈ e.source, (e x).1 = f x) :
    ∃ e' : OpenPartialHomeomorph M (Height d),
      x ∈ e'.source ∧ e'.source ⊆ c.source ∧
      ContMDiffOn (J E) (J (Height d)) ∞ e' e'.source ∧
      ContMDiffOn (J (Height d)) (J E) ∞ e'.symm e'.target ∧
      (∀ y ∈ e'.source, (e' y).1 = f y) ∧
      ∀ y ∈ e'.source, 0 < (fderiv ℝ (e' ∘ c.symm) (c y)).toLinearMap.det := by
  classical
  let B := c.symm.trans e
  let B' : PartialDiffeomorph (J (Height d)) (J (Height d)) (Height d) (Height d) ∞ :=
    { toPartialEquiv := B.toPartialEquiv, open_source := B.open_source, open_target := B.open_target,
      contMDiffOn_toFun := he.comp (hci.mono fun _ hy => hy.1) (fun _ hy => hy.2),
      contMDiffOn_invFun := hc.comp (hei.mono fun _ hy => hy.1) (fun _ hy => hy.2) }
  have hxB : c x ∈ B.source := by
    change c x ∈ c.target ∧ c.symm (c x) ∈ e.source
    exact ⟨c.map_source hcx, by rwa [c.left_inv hcx]⟩
  have hLoc : IsLocalDiffeomorphAt (J (Height d)) (J (Height d)) ∞ (e ∘ c.symm) (c x) :=
    B'.isLocalDiffeomorphAt _ _ _ hxB
  obtain ⟨L, hL⟩ := hLoc.isInvertible_mfderiv (by simp)
  rw [mfderiv_eq_fderiv] at hL
  have hD : fderiv ℝ (e ∘ c.symm) (c x) = L.toContinuousLinearMap := hL.symm
  have hNZ : (fderiv ℝ (e ∘ c.symm) (c x)).toLinearMap.det ≠ 0 := by
    rw [hD]
    exact L.toLinearEquiv.isUnit_det'.ne_zero
  obtain ⟨R, hR, hRHeight⟩ := exists_height_preserving_orientation_reversal hd
  let S : Height d ≃L[ℝ] Height d :=
    if 0 < (fderiv ℝ (e ∘ c.symm) (c x)).toLinearMap.det then ContinuousLinearEquiv.refl ℝ _ else R
  let S' := S.toHomeomorph.toOpenPartialHomeomorph
  let e₀ := e.trans S'
  have hSHeight (z : Height d) : (S z).1 = z.1 := by
    unfold S
    split_ifs with h
    · rfl
    · exact hRHeight z
  have hSrc : e₀.source = e.source := by simp [e₀, S', OpenPartialHomeomorph.trans_source]
  have hSm : ContMDiffOn (J E) (J (Height d)) ∞ e₀ e₀.source := by
    rw [hSrc]
    exact S.contDiff.contMDiff.comp_contMDiffOn he
  have hSi : ContMDiffOn (J (Height d)) (J E) ∞ e₀.symm e₀.target := by
    change ContMDiffOn _ _ ∞ (e.symm ∘ S.symm) e₀.target
    have ht : e₀.target = S.symm ⁻¹' e.target := by simp [e₀, S']
    exact hei.comp S.symm.contDiff.contMDiff.contMDiffOn (fun y hy => ht ▸ hy)
  let G := e₀ ∘ c.symm
  let O := (c.symm.trans e₀).source
  have hO : IsOpen O := (c.symm.trans e₀).open_source
  have hOG' : ContMDiffOn (J (Height d)) (J (Height d)) ∞ G O :=
    hSm.comp (hci.mono fun (_ : Height d) (hz : _ ∈ O) => hz.1) (fun _ hz => hz.2)
  have hOG : ContDiffOn ℝ ∞ G O := hOG'.contDiffOn
  have hC : ContinuousOn (fun z => (fderiv ℝ G z).toLinearMap.det) O :=
    ContinuousLinearMap.continuous_det.comp_continuousOn (hOG.continuousOn_fderiv_of_isOpen hO (by simp))
  have hPos : 0 < (fderiv ℝ G (c x)).toLinearMap.det := by
    have hDiff : DifferentiableAt ℝ (e ∘ c.symm) (c x) :=
      (hLoc.contMDiffAt.contDiffAt).differentiableAt (by simp)
    change 0 < (fderiv ℝ (S ∘ (e ∘ c.symm)) (c x)).toLinearMap.det
    rw [(S.hasFDerivAt.comp (c x) hDiff.hasFDerivAt).fderiv]
    change 0 < (S.toLinearMap.comp (fderiv ℝ (e ∘ c.symm) (c x)).toLinearMap).det
    rw [LinearMap.det_comp]
    unfold S
    split_ifs with h
    · change 0 < (LinearMap.id : Height d →ₗ[ℝ] Height d).det * _
      rwa [LinearMap.det_id, one_mul]
    · rw [hR, neg_one_mul]
      exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hNZ)
  let P := O ∩ (fun z => (fderiv ℝ G z).toLinearMap.det) ⁻¹' Ioi 0
  have hP : IsOpen P := hC.isOpen_inter_preimage hO isOpen_Ioi
  let U := c.source ∩ c ⁻¹' P
  have hU : IsOpen U := c.continuousOn.isOpen_inter_preimage c.open_source hP
  let e' := e₀.restrOpen U hU
  have hSrc' : e'.source = e₀.source ∩ U := OpenPartialHomeomorph.restrOpen_source e₀ U hU
  have hxO : c x ∈ O := by
    change c x ∈ c.target ∧ c.symm (c x) ∈ e₀.source
    rw [hSrc, c.left_inv hcx]
    exact ⟨c.map_source hcx, hex⟩
  have hxS : x ∈ e'.source := by
    rw [hSrc', hSrc]
    exact ⟨hex, hcx, hxO, hPos⟩
  have hSub : e'.source ⊆ e₀.source := hSrc'.symm ▸ inter_subset_left
  have hTar : e'.target ⊆ e₀.target := by
    intro y hy
    have h := e'.map_target hy
    have hEq : e₀ (e'.symm y) = y := e'.right_inv hy
    exact hEq ▸ e₀.map_source (hSub h)
  refine ⟨e', hxS, fun y hy => (hSrc' ▸ hy).2.1, hSm.mono hSub, hSi.mono hTar, ?_, ?_⟩
  · intro y hy
    change (S (e y)).1 = f y
    rw [hSHeight]
    exact hHeight y (hSrc ▸ hSub hy)
  · intro y hy
    change 0 < (fderiv ℝ G (c y)).toLinearMap.det
    have h : y ∈ e₀.source ∩ U := hSrc' ▸ hy
    exact h.2.2.2

end

end Uniruledness.AbelianCover
