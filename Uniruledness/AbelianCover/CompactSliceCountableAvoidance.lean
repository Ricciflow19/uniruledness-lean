import Uniruledness.AbelianCover.CompactAmbientTransversality
import Uniruledness.AbelianCover.CompactManifoldCountableAvoidance

/-! Moving a compact slice by an ambient isotopy permits avoidance
of countably many smooth images in its product with a height interval. -/

namespace Uniruledness.AbelianCover

open Function MeasureTheory Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev J (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := J ℝ
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {D F P N : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace P] [ChartedSpace D P] [IsManifold (J D) ∞ P] [SecondCountableTopology P]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold (J F) ∞ N]
  [T2Space N] [CompactSpace N] [Nonempty N]

set_option maxHeartbeats 8000000 in
/-- In a product with an open height interval, independently vary the
height and the ambient position of a smooth map of a compact level.
If the two source dimensions sum to less than the product dimension,
all countably many obstacles can be avoided by one level isotopy. -/
theorem exists_compact_slice_isotopy_avoiding_countable_cylinder_images
    (e : P → N) (he : ContMDiff (J D) (J F) ∞ e)
    {l u : ℝ} (hlu : l < u)
    {ι : Type} [Countable ι] (n : ι → ℕ) (B : ∀ i, Opens (Euc (n i)))
    (j : ∀ i, B i → N × ℝ) (hj : ∀ i, ContMDiff (J (Euc (n i))) ((J F).prod R) ∞ (j i))
    (hDim : ∀ i, finrank ℝ D + n i < finrank ℝ F + 1) :
    ∃ H : OpenPartialHomeomorph (N × ℝ) (N × ℝ),
      H.source = (univ : Set N) ×ˢ Ioo (-1 : ℝ) 2 ∧ H.target = H.source ∧
      ContMDiffOn ((J F).prod R) ((J F).prod R) ∞ H H.source ∧
      ContMDiffOn ((J F).prod R) ((J F).prod R) ∞ H.symm H.target ∧
      (∀ z ∈ H.source, (H z).2 = z.2) ∧ (∀ x : N, H (x, 0) = (x, 0)) ∧
      ∃ h ∈ Ioo l u, ∀ x i y, ((H (e x, 1)).1, h) ≠ j i y := by
  obtain ⟨m, U, S, hU, h0U, hSource, hTarget, hS, hSi, hS₀, hKeep, hSub⟩ :=
    exists_compact_manifold_submersive_diffeomorph_family (F := F) (M := N)
  let A := Euc m
  let : ChartedSpace (F × ℝ) (N × ℝ) := inferInstanceAs (ChartedSpace (ModelProd F ℝ) (N × ℝ))
  have hModel : J (F × ℝ) = (J F).prod R := modelWithCornersSelf_prod
  let : IsManifold (J (F × ℝ)) ∞ (N × ℝ) := by rw [hModel]; exact IsManifold.prod N ℝ
  have hj' (i : ι) : ContMDiff (J (Euc (n i))) (J (F × ℝ)) ∞ (j i) := by rw [hModel]; exact hj i
  let T (a : A × ℝ) (x : P) : N × ℝ := ((S (e x, a.1)).1, a.2)
  let V := U ×ˢ Ioo l u
  have hV : IsOpen V := hU.prod isOpen_Ioo
  have hT : ContMDiffOn ((J (A × ℝ)).prod (J D)) (J (F × ℝ)) ∞ (uncurry T) (V ×ˢ univ) := by
    rw [hModel]
    have hPair : ContMDiff ((J (A × ℝ)).prod (J D)) ((J F).prod (J A)) ∞
        (fun z : (A × ℝ) × P => (e z.2, z.1.1)) :=
      (he.comp contMDiff_snd).prodMk (contDiff_fst.contMDiff.comp contMDiff_fst)
    have hs : MapsTo (fun z : (A × ℝ) × P => (e z.2, z.1.1)) (V ×ˢ univ) S.source :=
      fun _ hz => hSource.symm ▸ ⟨mem_univ _, hz.1.1⟩
    exact (contMDiff_fst.comp_contMDiffOn (hS.comp hPair.contMDiffOn hs)).prodMk
      (contDiff_snd.contMDiff.comp contMDiff_fst).contMDiffOn
  have hOnto (a : A × ℝ) (x : P) (ha : a ∈ V) :
      Surjective (mfderiv (J (A × ℝ)) (J (F × ℝ)) (fun b => T b x) a) := by
    let g (b : A) := (S (e x, b)).1
    have hAt : MDifferentiableAt (J A) (J F) g a.1 :=
      ((contMDiff_fst.contMDiffAt.comp a.1
        ((hS.contMDiffAt (S.open_source.mem_nhds (hSource.symm ▸ ⟨mem_univ (e x), ha.1⟩))).comp a.1
          ((contMDiff_const.prodMk contMDiff_id) a.1))).mdifferentiableAt (by simp))
    have hFst : MDifferentiableAt (J (A × ℝ)) (J A) (Prod.fst : A × ℝ → A) a :=
      (show ContDiff ℝ ∞ (Prod.fst : A × ℝ → A) from contDiff_fst).contMDiff.mdifferentiableAt (by simp)
    have hSnd : MDifferentiableAt (J (A × ℝ)) R (Prod.snd : A × ℝ → ℝ) a :=
      (show ContDiff ℝ ∞ (Prod.snd : A × ℝ → ℝ) from contDiff_snd).contMDiff.mdifferentiableAt (by simp)
    have hComp : MDifferentiableAt (J (A × ℝ)) (J F) (g ∘ Prod.fst) a := hAt.comp a hFst
    rw [hModel]
    change Surjective (mfderiv (J (A × ℝ)) ((J F).prod R) (fun b => ((g ∘ Prod.fst) b, b.2)) a)
    rw [mfderiv_prodMk hComp hSnd, mfderiv_comp a hAt hFst,
      mfderiv_eq_fderiv, mfderiv_eq_fderiv, fderiv_fst, fderiv_snd]
    intro v
    obtain ⟨w, hw⟩ := hSub (e x) a.1 ha.1 v.1
    exact ⟨(w, v.2), Prod.ext hw rfl⟩
  let Bad (i : ι) := {a ∈ V | ∃ x y, T a x = j i y}
  let μ : Measure (A × ℝ) := Measure.addHaar (G := A × ℝ)
  have hBad (i : ι) : μ (Bad i) = 0 := by
    apply measure_intersection_parameters_eq_zero_of_finrank_lt μ T hV hT (j i) (hj' i)
      (fun a x _ ha _ => hOnto a x ha)
    simpa only [finrank_euclideanSpace_fin, finrank_prod, finrank_self] using hDim i
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0U)
  obtain ⟨a, ha, hGood⟩ : ∃ a ∈ ball (0 : A) (ε / 2) ×ˢ Ioo l u, a ∉ ⋃ i, Bad i := by
    by_contra! h
    have hOpen : IsOpen (ball (0 : A) (ε / 2) ×ˢ Ioo l u) := isOpen_ball.prod isOpen_Ioo
    have hNonempty : (ball (0 : A) (ε / 2) ×ˢ Ioo l u).Nonempty :=
      ⟨(0, (l + u) / 2), mem_ball_self (half_pos hε), by constructor <;> linarith⟩
    exact (hOpen.measure_pos μ hNonempty).not_ge ((measure_iUnion_null hBad) ▸ measure_mono h)
  let p (t : ℝ) := t • a.1
  have hp : ContMDiff R (J A) ∞ p := (contDiff_id.smul contDiff_const).contMDiff
  have hBall (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 2) : p t ∈ U := by
    apply hεU
    rw [mem_ball_zero_iff, show ‖p t‖ = |t| * ‖a.1‖ by rw [norm_smul, Real.norm_eq_abs]]
    have ht' : |t| < 2 := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
    exact (mul_le_mul_of_nonneg_right ht'.le (norm_nonneg a.1)).trans_lt
      (by linarith [mem_ball_zero_iff.mp ha.1])
  obtain ⟨H, hHS, hHT, hH, hHi, hEq⟩ := exists_time_preserving_pullback_of_parameter_family
    S hS hSi hKeep p hp isOpen_Ioo (fun x t ht => hSource.symm ▸ ⟨mem_univ _, hBall t ht⟩)
    (fun x t ht => hTarget.symm ▸ ⟨mem_univ _, hBall t ht⟩)
  have hZero : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by norm_num
  have hOne : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by norm_num
  refine ⟨H, hHS, hHT.trans hHS.symm, hH, hHi, fun z hz => by
      have hh := congrArg (Prod.snd : N × ℝ → ℝ) (hEq z hz)
      exact hh, ?_, a.2, ha.2, ?_⟩
  · intro x
    simpa [p, hS₀] using hEq (x, 0) (hHS.symm ▸ ⟨mem_univ _, hZero⟩)
  · intro x i y hMeet
    have h₁ := congrArg (Prod.fst : N × ℝ → N) (hEq (e x, 1) (hHS.symm ▸ ⟨mem_univ _, hOne⟩))
    have hT₁ : T a x = ((H (e x, 1)).1, a.2) := by simp only [T, h₁, p, one_smul]
    have haU : a ∈ V := ⟨by simpa only [p, one_smul] using hBall 1 hOne, ha.2⟩
    exact hGood (mem_iUnion.mpr ⟨i, haU, x, y, hT₁.trans hMeet⟩)

end

end Uniruledness.AbelianCover
