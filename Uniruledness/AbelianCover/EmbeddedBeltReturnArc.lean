import Uniruledness.AbelianCover.CollaredBeltReturnPath
import Uniruledness.AbelianCover.RelativeEmbeddingIntoCompactManifold

/-! General position makes the return arc embedded while
retaining its linear handle germs and avoiding the belt. -/

namespace Uniruledness.AbelianCover

open Function Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {M F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M]

private abbrev R := 𝓘(ℝ, ℝ)
private abbrev J (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)

private theorem affine_parameter_mfderiv_injective (m b t : ℝ) (hm : m ≠ 0) :
    Injective (mfderiv R R (fun x : ℝ => m * x + b) t) := by
  have h : HasDerivAt (fun x : ℝ => m * x + b) m t := by
    simpa only [mul_one, id_eq] using ((hasDerivAt_id t).const_mul m).add_const b
  rw [mfderiv_eq_fderiv, h.hasFDerivAt.fderiv]
  change Injective ((1 : ℝ →L[ℝ] ℝ).smulRight m)
  intro x y hxy
  change x * m = y * m at hxy
  exact mul_right_cancel₀ hm hxy

set_option maxHeartbeats 12000000 in
/-- A belt-avoiding return path can be replaced by a
smooth embedded arc with the same linear handle germs.
Its interior is disjoint from the central diameter. -/
theorem exists_embedded_return_arc_avoiding_belt_and_diameter
    {r : ℝ} (hr : 0 < r) (axis : ℝ → M)
    (hAxisCont : ContinuousOn axis (HandleAxis r)) (hAxisInj : InjOn axis (HandleAxis r))
    (hAxisSm : ContMDiffOn R (J F) ∞ axis (Ioo (-r) r))
    (hAxisImm : ∀ v ∈ Ioo (-r) r, Injective (mfderiv R (J F) axis v))
    {B : Set M} (hB : IsClosed B) (hAxisB : ∀ v ∈ HandleAxis r, axis v ∈ B ↔ v = 0)
    (back : Path (axis r) (axis (-r))) (hBack : ∀ t, back t ∉ B)
    (k : ℝ → M) (hk : ContMDiff R (J F) ∞ k)
    (hObstacle : axis '' Icc (-r / 2) (r / 2) ⊆ range k)
    (hDim : 2 < finrank ℝ F) :
    let K := Icc (1 / 4 : ℝ) (7 / 8)
    ∃ g : ℝ → M, ContMDiffOn R (J F) ∞ g K ∧ IsClosedEmbedding (fun x : K => g x.val) ∧
      (∀ x ∈ K, Injective (mfderiv R (J F) g x)) ∧ MapsTo g K Bᶜ ∧
      (∀ x ∈ Icc (1 / 4 : ℝ) (3 / 8), g x = axis (2 * r * x)) ∧
      (∀ x ∈ Icc (13 / 16 : ℝ) (7 / 8), g x = axis (4 * r * (x - 1))) ∧
      Disjoint (g '' Ioo (1 / 4 : ℝ) (7 / 8)) (axis '' Icc (-r / 2) (r / 2)) := by
  let A : C(HandleAxis r, M) := ⟨fun x => axis x.val, continuousOn_iff_continuous_domRestrict.mp hAxisCont⟩
  obtain ⟨f, hF₁, hF₂, hFB⟩ := exists_collared_belt_return_path hr A B
    (fun x => hAxisB x.val x.property) back hBack
  let K := Icc (1 / 4 : ℝ) (7 / 8)
  let L₁ := Icc (1 / 4 : ℝ) (3 / 8)
  let L₂ := Icc (13 / 16 : ℝ) (7 / 8)
  let L := L₁ ∪ L₂
  let O₁ := Ioo (0 : ℝ) (1 / 2)
  let O₂ := Ioo (3 / 4 : ℝ) 1
  let O := O₁ ∪ O₂
  have hLK₁ : L₁ ⊆ K := Icc_subset_Icc le_rfl (by norm_num)
  have hLK₂ : L₂ ⊆ K := Icc_subset_Icc (by norm_num) le_rfl
  have hLO₁ : L₁ ⊆ O₁ := Icc_subset_Ioo (by norm_num) (by norm_num)
  have hLO₂ : L₂ ⊆ O₂ := Icc_subset_Ioo (by norm_num) (by norm_num)
  have hLK : L ⊆ K := union_subset hLK₁ hLK₂
  have hLO : L ⊆ O := union_subset_union hLO₁ hLO₂
  let F₁ (t : ℝ) := 2 * r * t
  let F₂ (t : ℝ) := 4 * r * (t - 1)
  have hEq₁ : EqOn f (axis ∘ F₁) O₁ := by
    intro t ht
    obtain ⟨z, hz, htz⟩ := hF₁ t ht
    exact htz.trans (congrArg axis hz)
  have hEq₂ : EqOn f (axis ∘ F₂) O₂ := by
    intro t ht
    obtain ⟨z, hz, htz⟩ := hF₂ t ht
    exact htz.trans (congrArg axis hz)
  have hDom₁ (t : ℝ) (ht : t ∈ O₁) : F₁ t ∈ Ioo 0 r := by
    exact ⟨mul_pos (mul_pos (by norm_num) hr) ht.1,
      by dsimp [F₁]; nlinarith [mul_pos hr (sub_pos.mpr ht.2)]⟩
  have hDom₂ (t : ℝ) (ht : t ∈ O₂) : F₂ t ∈ Ioo (-r) 0 := by
    exact ⟨by dsimp [F₂]; nlinarith [mul_pos hr (sub_pos.mpr ht.1)],
      mul_neg_of_pos_of_neg (mul_pos (by norm_num) hr) (sub_neg.mpr ht.2)⟩
  have hMap₁ : MapsTo F₁ O₁ (Ioo (-r) r) := fun t ht =>
    ⟨(neg_neg_of_pos hr).trans (hDom₁ t ht).1, (hDom₁ t ht).2⟩
  have hMap₂ : MapsTo F₂ O₂ (Ioo (-r) r) := fun t ht =>
    ⟨(hDom₂ t ht).1, (hDom₂ t ht).2.trans hr⟩
  have hSm₁ : ContMDiff R R ∞ F₁ := (contDiff_const.mul contDiff_id).contMDiff
  have hSm₂ : ContMDiff R R ∞ F₂ := (contDiff_const.mul (contDiff_id.sub contDiff_const)).contMDiff
  have hComp₁ := hAxisSm.comp hSm₁.contMDiffOn hMap₁
  have hComp₂ := hAxisSm.comp hSm₂.contMDiffOn hMap₂
  have hSmooth : ContMDiffOn R (J F) ∞ f O :=
    (hComp₁.congr (fun t ht => hEq₁ ht)).union_of_isOpen
      (hComp₂.congr (fun t ht => hEq₂ ht)) isOpen_Ioo isOpen_Ioo
  have hInj : InjOn f L := by
    intro x hx y hy he
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · have heq := hAxisInj (Ioo_subset_Icc_self (hMap₁ (hLO₁ hx)))
        (Ioo_subset_Icc_self (hMap₁ (hLO₁ hy))) ((hEq₁ (hLO₁ hx)).symm.trans (he.trans (hEq₁ (hLO₁ hy))))
      exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hr.ne') heq
    · have heq := hAxisInj (Ioo_subset_Icc_self (hMap₁ (hLO₁ hx)))
        (Ioo_subset_Icc_self (hMap₂ (hLO₂ hy))) ((hEq₁ (hLO₁ hx)).symm.trans (he.trans (hEq₂ (hLO₂ hy))))
      exfalso
      linarith [(hDom₁ x (hLO₁ hx)).1, (hDom₂ y (hLO₂ hy)).2]
    · have heq := hAxisInj (Ioo_subset_Icc_self (hMap₂ (hLO₂ hx)))
        (Ioo_subset_Icc_self (hMap₁ (hLO₁ hy))) ((hEq₂ (hLO₂ hx)).symm.trans (he.trans (hEq₁ (hLO₁ hy))))
      exfalso
      linarith [(hDom₂ x (hLO₂ hx)).2, (hDom₁ y (hLO₁ hy)).1]
    · have heq := hAxisInj (Ioo_subset_Icc_self (hMap₂ (hLO₂ hx)))
        (Ioo_subset_Icc_self (hMap₂ (hLO₂ hy))) ((hEq₂ (hLO₂ hx)).symm.trans (he.trans (hEq₂ (hLO₂ hy))))
      exact sub_left_inj.mp (mul_left_cancel₀ (mul_ne_zero (by norm_num) hr.ne') heq)
  have hImm₁ (t : ℝ) : Injective (mfderiv R R F₁ t) := by
    have he₁ : F₁ = fun x => (2 * r) * x + 0 := funext fun _ => (add_zero _).symm
    rw [he₁]
    exact affine_parameter_mfderiv_injective (2 * r) 0 t (mul_ne_zero (by norm_num) hr.ne')
  have hImm₂ (t : ℝ) : Injective (mfderiv R R F₂ t) := by
    have he₂ : F₂ = fun x => (4 * r) * x + (-(4 * r)) := funext fun _ => by dsimp [F₂]; ring
    rw [he₂]
    exact affine_parameter_mfderiv_injective (4 * r) (-(4 * r)) t (mul_ne_zero (by norm_num) hr.ne')
  have hImmF (x : ℝ) (hx : x ∈ L) : Injective (mfderiv R (J F) f x) := by
    rcases hx with hx | hx
    · have hxO := hLO₁ hx
      have he : f =ᶠ[𝓝 x] axis ∘ F₁ := (isOpen_Ioo.eventually_mem hxO).mono fun y hy => hEq₁ hy
      rw [he.mfderiv_eq, mfderiv_comp x
        ((hAxisSm.contMDiffAt (isOpen_Ioo.mem_nhds (hMap₁ hxO))).mdifferentiableAt (by simp))
        ((hSm₁ x).mdifferentiableAt (by simp))]
      exact (hAxisImm _ (hMap₁ hxO)).comp (hImm₁ x)
    · have hxO := hLO₂ hx
      have he : f =ᶠ[𝓝 x] axis ∘ F₂ := (isOpen_Ioo.eventually_mem hxO).mono fun y hy => hEq₂ hy
      rw [he.mfderiv_eq, mfderiv_comp x
        ((hAxisSm.contMDiffAt (isOpen_Ioo.mem_nhds (hMap₂ hxO))).mdifferentiableAt (by simp))
        ((hSm₂ x).mdifferentiableAt (by simp))]
      exact (hAxisImm _ (hMap₂ hxO)).comp (hImm₂ x)
  have hD₁ : 2 * finrank ℝ ℝ < finrank ℝ F := by simpa using hDim
  have hD₂ : finrank ℝ ℝ + finrank ℝ ℝ < finrank ℝ F := by simpa using hDim
  obtain ⟨g, hg, hEmb, hImm, hDisj, hGB, ⟨H⟩⟩ :=
    exists_relative_immersed_embedding_into_compact_manifold_in_open_region f
      (K := K) (L := L) (O := O) isCompact_Icc (isClosed_Icc.union isClosed_Icc)
      hLK (isOpen_Ioo.union isOpen_Ioo) hLO hSmooth hk hD₁ hD₂ hInj hImmF
      isCompact_Icc Subset.rfl hB.isOpen_compl hFB
  have hFix (x : ℝ) (hx : x ∈ L) : g x = f x :=
    (H.fst_eq_snd (show (⟨x, hLK hx⟩ : K) ∈ Subtype.val ⁻¹' L from hx)).symm
  have hG₁ (x : ℝ) (hx : x ∈ L₁) : g x = axis (2 * r * x) :=
    (hFix x (Or.inl hx)).trans (hEq₁ (hLO₁ hx))
  have hG₂ (x : ℝ) (hx : x ∈ L₂) : g x = axis (4 * r * (x - 1)) :=
    (hFix x (Or.inr hx)).trans (hEq₂ (hLO₂ hx))
  refine ⟨g, hg, hEmb, hImm, hGB, hG₁, hG₂, Set.disjoint_left.mpr ?_⟩
  rintro y ⟨x, hx, rfl⟩ ⟨z, hz, he⟩
  by_cases hxL : x ∈ L
  · have hzAll : z ∈ HandleAxis r := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    rcases hxL with hx₁ | hx₂
    · have hEq := hAxisInj hzAll (Ioo_subset_Icc_self (hMap₁ (hLO₁ hx₁))) (he.trans (hG₁ x hx₁))
      dsimp [F₁] at hEq
      nlinarith [hz.2, mul_pos hr (sub_pos.mpr hx.1)]
    · have hEq := hAxisInj hzAll (Ioo_subset_Icc_self (hMap₂ (hLO₂ hx₂))) (he.trans (hG₂ x hx₂))
      dsimp [F₂] at hEq
      nlinarith [hz.1, mul_pos hr (sub_pos.mpr hx.2)]
  · exact Set.disjoint_left.mp hDisj ⟨x, ⟨Ioo_subset_Icc_self hx, hxL⟩, rfl⟩
      (hObstacle ⟨z, hz, he⟩)

end

end Uniruledness.AbelianCover
