import Uniruledness.AbelianCover.CompactManifoldTranslationPerturbation
import Uniruledness.AbelianCover.ParametricTransverseIntersections

/-! Two compact smooth maps of complementary dimensions can
be made transverse by an ambient diffeomorphism in a smooth
isotopy starting at the identity. -/

namespace Uniruledness.AbelianCover

open Function MeasureTheory Metric Module Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)

section Family

variable {F A M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [TopologicalSpace M] [ChartedSpace F M]

omit [NormedSpace ℝ A] in
/-- The inverse of a parameter-preserving partial diffeomorphism
of a product preserves that parameter as well. -/
theorem parameter_eq_symm_of_preserved
    (S : OpenPartialHomeomorph (M × A) (M × A))
    (hKeep : ∀ z ∈ S.source, (S z).2 = z.2) {z : M × A} (hz : z ∈ S.target) :
    (S.symm z).2 = z.2 := by
  rw [← hKeep (S.symm z) (S.map_target hz), S.right_inv hz]

/-- Take a fixed-parameter slice of a parameter-preserving
smooth partial diffeomorphism of the product. -/
def diffeomorphSliceOfParameterFamily
    (S : OpenPartialHomeomorph (M × A) (M × A))
    (hS : ContMDiffOn ((Model F).prod (Model A)) ((Model F).prod (Model A)) ∞ S S.source)
    (hSi : ContMDiffOn ((Model F).prod (Model A)) ((Model F).prod (Model A)) ∞ S.symm S.target)
    (hKeep : ∀ z ∈ S.source, (S z).2 = z.2) (a : A)
    (hSrc : ∀ x : M, (x, a) ∈ S.source) (hTgt : ∀ x : M, (x, a) ∈ S.target) :
    M ≃ₘ^∞⟮Model F, Model F⟯ M where
  toFun x := (S (x, a)).1
  invFun y := (S.symm (y, a)).1
  left_inv x := by
    have hPair : ((S (x, a)).1, a) = S (x, a) := Prod.ext rfl (hKeep _ (hSrc x)).symm
    change (S.symm ((S (x, a)).1, a)).1 = x
    rw [hPair, S.left_inv (hSrc x)]
  right_inv y := by
    have hPair : ((S.symm (y, a)).1, a) = S.symm (y, a) :=
      Prod.ext rfl (parameter_eq_symm_of_preserved S hKeep (hTgt y)).symm
    change (S ((S.symm (y, a)).1, a)).1 = y
    rw [hPair, S.right_inv (hTgt y)]
  contMDiff_toFun := by
    intro x
    have hAt := hS.contMDiffAt (S.open_source.mem_nhds (hSrc x))
    exact contMDiff_fst.contMDiffAt.comp x (hAt.comp x ((contMDiff_id.prodMk contMDiff_const) x))
  contMDiff_invFun := by
    intro x
    have hAt := hSi.contMDiffAt (S.open_target.mem_nhds (hTgt x))
    exact contMDiff_fst.contMDiffAt.comp x (hAt.comp x ((contMDiff_id.prodMk contMDiff_const) x))

/-- Pull a parameter family back along a smooth parameter path. -/
theorem exists_time_preserving_pullback_of_parameter_family
    (S : OpenPartialHomeomorph (M × A) (M × A))
    (hS : ContMDiffOn ((Model F).prod (Model A)) ((Model F).prod (Model A)) ∞ S S.source)
    (hSi : ContMDiffOn ((Model F).prod (Model A)) ((Model F).prod (Model A)) ∞ S.symm S.target)
    (hKeep : ∀ z ∈ S.source, (S z).2 = z.2)
    (a : ℝ → A) (ha : ContMDiff (Model ℝ) (Model A) ∞ a)
    {I : Set ℝ} (hI : IsOpen I)
    (hSrc : ∀ x : M, ∀ t ∈ I, (x, a t) ∈ S.source)
    (hTgt : ∀ x : M, ∀ t ∈ I, (x, a t) ∈ S.target) :
    ∃ H : OpenPartialHomeomorph (M × ℝ) (M × ℝ),
      H.source = (univ : Set M) ×ˢ I ∧ H.target = (univ : Set M) ×ˢ I ∧
      ContMDiffOn ((Model F).prod (Model ℝ)) ((Model F).prod (Model ℝ)) ∞ H H.source ∧
      ContMDiffOn ((Model F).prod (Model ℝ)) ((Model F).prod (Model ℝ)) ∞ H.symm H.target ∧
      ∀ z ∈ H.source, H z = ((S (z.1, a z.2)).1, z.2) := by
  let V := (univ : Set M) ×ˢ I
  let p (z : M × ℝ) := (z.1, a z.2)
  let H (z : M × ℝ) := ((S (p z)).1, z.2)
  let K (z : M × ℝ) := ((S.symm (p z)).1, z.2)
  have hp : ContMDiff ((Model F).prod (Model ℝ)) ((Model F).prod (Model A)) ∞ p :=
    contMDiff_fst.prodMk (ha.comp contMDiff_snd)
  have hMapS : MapsTo p V S.source := fun z hz => hSrc z.1 z.2 hz.2
  have hMapT : MapsTo p V S.target := fun z hz => hTgt z.1 z.2 hz.2
  have hH : ContMDiffOn ((Model F).prod (Model ℝ)) ((Model F).prod (Model ℝ)) ∞ H V :=
    (contMDiff_fst.comp_contMDiffOn (hS.comp hp.contMDiffOn hMapS)).prodMk
      contMDiff_snd.contMDiffOn
  have hK : ContMDiffOn ((Model F).prod (Model ℝ)) ((Model F).prod (Model ℝ)) ∞ K V :=
    (contMDiff_fst.comp_contMDiffOn (hSi.comp hp.contMDiffOn hMapT)).prodMk
      contMDiff_snd.contMDiffOn
  have hBack (z : M × ℝ) (hz : z ∈ V) : K (H z) = z := by
    have hPair : ((S (p z)).1, a z.2) = S (p z) :=
      Prod.ext rfl (hKeep _ (hSrc z.1 z.2 hz.2)).symm
    apply Prod.ext
    · change (S.symm ((S (p z)).1, a z.2)).1 = z.1
      rw [hPair, S.left_inv (hSrc z.1 z.2 hz.2)]
    · rfl
  have hForth (z : M × ℝ) (hz : z ∈ V) : H (K z) = z := by
    have hPair : ((S.symm (p z)).1, a z.2) = S.symm (p z) :=
      Prod.ext rfl (parameter_eq_symm_of_preserved S hKeep (hTgt z.1 z.2 hz.2)).symm
    apply Prod.ext
    · change (S ((S.symm (p z)).1, a z.2)).1 = z.1
      rw [hPair, S.right_inv (hTgt z.1 z.2 hz.2)]
    · rfl
  let T : OpenPartialHomeomorph (M × ℝ) (M × ℝ) :=
    { toFun := H
      invFun := K
      source := V
      target := V
      map_source' := fun z hz => ⟨mem_univ _, hz.2⟩
      map_target' := fun z hz => ⟨mem_univ _, hz.2⟩
      left_inv' := hBack
      right_inv' := hForth
      open_source := isOpen_univ.prod hI
      open_target := isOpen_univ.prod hI
      continuousOn_toFun := hH.continuousOn
      continuousOn_invFun := hK.continuousOn }
  exact ⟨T, rfl, rfl, hH, hK, fun _ _ => rfl⟩

end Family

section Transversality

variable {D D' F P Q M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [NormedSpace ℝ D'] [FiniteDimensional ℝ D']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace P] [ChartedSpace D P] [IsManifold 𝓘(ℝ, D) ∞ P]
  [SecondCountableTopology P] [CompactSpace P]
  [TopologicalSpace Q] [ChartedSpace D' Q] [IsManifold 𝓘(ℝ, D') ∞ Q]
  [SecondCountableTopology Q] [CompactSpace Q]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M]

set_option maxHeartbeats 5200000 in
/-- Move the first map by an ambient isotopy so that its image
meets the second image transversely and in finitely many points. -/
theorem exists_transverse_intersection_after_compact_ambient_isotopy_of_finrank_le
    (e : P → M) (j : Q → M)
    (he : ContMDiff (Model D) (Model F) ∞ e) (hj : ContMDiff (Model D') (Model F) ∞ j)
    (hDim : finrank ℝ D + finrank ℝ D' ≤ finrank ℝ F) :
    ∃ H : OpenPartialHomeomorph (M × ℝ) (M × ℝ),
      H.source = (univ : Set M) ×ˢ Ioo (-1 : ℝ) 2 ∧ H.target = H.source ∧
      ContMDiffOn ((Model F).prod (Model ℝ)) ((Model F).prod (Model ℝ)) ∞ H H.source ∧
      ContMDiffOn ((Model F).prod (Model ℝ)) ((Model F).prod (Model ℝ)) ∞ H.symm H.target ∧
      (∀ z ∈ H.source, (H z).2 = z.2) ∧ (∀ x : M, H (x, 0) = (x, 0)) ∧
      let e₁ (x : P) := (H (e x, 1)).1
      (∀ x y, e₁ x = j y → IsTransverseIntersectionAt (D := D) (D' := D') (F := F) e₁ j x y) ∧
      (range e₁ ∩ range j).Finite := by
  obtain ⟨n, U, S, hU, h0U, hSource, hTarget, hS, hSi, hS₀, hKeep, hSub⟩ :=
    exists_compact_manifold_submersive_diffeomorph_family (F := F) (M := M)
  let A := EuclideanSpace ℝ (Fin n)
  let T (z : M × A) := (S z).1
  have hT : ContMDiffOn ((Model F).prod (Model A)) (Model F) ∞ T ((univ : Set M) ×ˢ U) :=
    hSource ▸ contMDiff_fst.comp_contMDiffOn hS
  let Bad : Set A := Prod.fst '' {z : A × (P × Q) |
    z.1 ∈ U ∧ T (e z.2.1, z.1) = j z.2.2 ∧
    ¬ IsTransverseIntersectionAt (D := D) (D' := D') (F := F) (fun x => T (e x, z.1)) j z.2.1 z.2.2}
  have hNull : volume Bad = 0 :=
    measure_nontransverse_intersection_parameters_eq_zero_of_finrank_le volume T hU hT hSub e j he hj hDim
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0U)
  obtain ⟨a, ha, hGood⟩ : ∃ a ∈ ball (0 : A) (ε / 2), a ∉ Bad := by
    by_contra! h
    have hp : 0 < volume (ball (0 : A) (ε / 2)) :=
      isOpen_ball.measure_pos volume ⟨0, mem_ball_self (half_pos hε)⟩
    exact hp.not_ge (hNull ▸ measure_mono h)
  let p (t : ℝ) := t • a
  have hp : ContMDiff (Model ℝ) (Model A) ∞ p := (contDiff_id.smul contDiff_const).contMDiff
  have hBall (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 2) : p t ∈ U := by
    apply hεU
    rw [mem_ball_zero_iff, show ‖p t‖ = |t| * ‖a‖ by rw [norm_smul, Real.norm_eq_abs]]
    have ht' : |t| < 2 := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
    exact (mul_le_mul_of_nonneg_right ht'.le (norm_nonneg a)).trans_lt
      (by linarith [mem_ball_zero_iff.mp ha])
  have hSrc (x : M) (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 2) : (x, p t) ∈ S.source :=
    hSource.symm ▸ ⟨mem_univ _, hBall t ht⟩
  have hTgt (x : M) (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 2) : (x, p t) ∈ S.target :=
    hTarget.symm ▸ ⟨mem_univ _, hBall t ht⟩
  obtain ⟨H, hHS, hHT, hH, hHi, hEq⟩ :=
    exists_time_preserving_pullback_of_parameter_family S hS hSi hKeep p hp isOpen_Ioo hSrc hTgt
  have hZero : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by norm_num
  have hOne : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by norm_num
  have hH0 (x : M) : H (x, 0) = (x, 0) := by
    have h := hEq (x, 0) (hHS.symm ▸ ⟨mem_univ _, hZero⟩)
    simpa [p, hS₀] using h
  have hH1 (x : M) : (H (x, 1)).1 = T (x, a) := by
    have h := congrArg (Prod.fst : M × ℝ → M) (hEq (x, 1) (hHS.symm ▸ ⟨mem_univ _, hOne⟩))
    simpa [p, T] using h
  have hTime (z : M × ℝ) (hz : z ∈ H.source) : (H z).2 = z.2 := by
    have h := congrArg (Prod.snd : M × ℝ → ℝ) (hEq z hz)
    exact h
  let e₁ (x : P) := (H (e x, 1)).1
  have hE₁ : ContMDiff (Model D) (Model F) ∞ e₁ :=
    (diffeomorphSliceOfParameterFamily H hH hHi hTime 1
      (fun x => hHS.symm ▸ ⟨mem_univ _, hOne⟩)
      (fun x => hHT.symm ▸ ⟨mem_univ _, hOne⟩)).contMDiff.comp he
  have hEeq : e₁ = fun x => T (e x, a) := funext fun x => hH1 (e x)
  have hTrans (x : P) (y : Q) (h : e₁ x = j y) :
      IsTransverseIntersectionAt (D := D) (D' := D') (F := F) e₁ j x y := by
    rw [hEeq] at h ⊢
    by_contra hn
    have haU : a ∈ U := by simpa [p] using hBall 1 hOne
    exact hGood ⟨(a, x, y), ⟨haU, h, hn⟩, rfl⟩
  have hFinite : (range e₁ ∩ range j).Finite := by
    rcases hDim.eq_or_lt with h | h
    · exact finite_intersection_of_complementary_transverse_maps_in_charts e₁ j hE₁ hj h hTrans
    · have hEmpty : range e₁ ∩ range j = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro u ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        exact h.not_ge (hTrans x y (hx.trans hy.symm)).finrank_le
      rw [hEmpty]
      exact finite_empty
  exact ⟨H, hHS, hHT.trans hHS.symm, hH, hHi, hTime, hH0, hTrans, hFinite⟩

/-- Move the first map by an ambient isotopy so that its image
meets the second image transversely and in finitely many points. -/
theorem exists_transverse_intersection_after_compact_ambient_isotopy
    (e : P → M) (j : Q → M)
    (he : ContMDiff (Model D) (Model F) ∞ e) (hj : ContMDiff (Model D') (Model F) ∞ j)
    (hDim : finrank ℝ D + finrank ℝ D' = finrank ℝ F) :
    ∃ H : OpenPartialHomeomorph (M × ℝ) (M × ℝ),
      H.source = (univ : Set M) ×ˢ Ioo (-1 : ℝ) 2 ∧ H.target = H.source ∧
      ContMDiffOn ((Model F).prod (Model ℝ)) ((Model F).prod (Model ℝ)) ∞ H H.source ∧
      ContMDiffOn ((Model F).prod (Model ℝ)) ((Model F).prod (Model ℝ)) ∞ H.symm H.target ∧
      (∀ z ∈ H.source, (H z).2 = z.2) ∧ (∀ x : M, H (x, 0) = (x, 0)) ∧
      let e₁ (x : P) := (H (e x, 1)).1
      (∀ x y, e₁ x = j y → IsTransverseIntersectionAt (D := D) (D' := D') (F := F) e₁ j x y) ∧
      (range e₁ ∩ range j).Finite :=
  exists_transverse_intersection_after_compact_ambient_isotopy_of_finrank_le e j he hj hDim.le

end Transversality

end

end Uniruledness.AbelianCover
