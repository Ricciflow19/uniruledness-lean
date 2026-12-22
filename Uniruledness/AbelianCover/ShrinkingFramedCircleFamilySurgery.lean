import Uniruledness.AbelianCover.FramedCircleFamilySurgeryCover
import Uniruledness.AbelianCover.FramedCircleFamilyContraction
import Uniruledness.AbelianCover.FramedCircleCapScaling

/-! Shrinking the disjoint surgery tubes and their radial cutoffs
preserves the actual surgery result with its cap coordinates rescaled. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))

variable {M Y ι : Type} [Finite ι] [TopologicalSpace M] [T2Space M] [TopologicalSpace Y]
  {n : ℕ} [ChartedSpace (Euc (n + 2)) M] [ChartedSpace (Euc (n + 2)) Y]

set_option maxHeartbeats 8500000 in
/-- A family surgery at given cutoffs has an exact cover at the
proportionally smaller cutoffs in any restrictions of the original
framed germs. The original final manifold and marked cap maps are
carried by the ambient contraction and the cap disk scaling. -/
theorem exists_shrunk_framedCircleFamilySurgeryCover
    (A B : ι → FramedInteriorCircleTube (J n) M (n + 1))
    {a b κ : ℝ} (ha : 0 < a) (hab : a < b) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hDisj : Pairwise (fun i j => Disjoint (A i).tube.target (A j).tube.target))
    (hRad : ∀ i, b < (A i).radius) (hRad' : ∀ i, κ * b < (B i).radius)
    (hGerm : ∀ i p v, ‖v‖ ≤ κ * b → (B i).tube (p, v) = (A i).tube (p, v))
    (ρ : ι → M → ℝ) (hρ : ∀ i, Continuous (ρ i))
    (hRadius : ∀ i p v, ‖v‖ ≤ b → ρ i ((A i).tube (p, v)) = ‖v‖)
    (hBelow : ∀ i, ρ i ⁻¹' Iio b = (A i).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) b))
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y) :
    ∃ (σ : ι → M → ℝ) (hσ : ∀ i, Continuous (σ i)),
      (∀ i p v, ‖v‖ ≤ κ * b → σ i ((B i).tube (p, v)) = ‖v‖) ∧
      (∀ i u, u ≤ κ * b → σ i ⁻¹' Iio u = (B i).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) u)) ∧
      (∀ i, EqOn (σ i) (fun _ => κ * b) (B i).tube.targetᶜ) ∧
      ∃ (T : FramedCircleFamilySurgeryCover B (κ * a) (κ * b) (circleFamilySurgeryExterior (κ * a) hσ) Y)
        (D : M ≃ₘ^∞⟮J n, J n⟯ M),
        EqOn D id (⋃ i, (A i).tube.target)ᶜ ∧
        (∀ (x : circleFamilySurgeryExterior a hρ) (z : circleFamilySurgeryExterior (κ * a) hσ),
          z.val = D x.val → T.exterior z = S.exterior x) ∧
        (∀ i (y : circleSurgeryCap n b), T.cap i ⟨(κ • y.val.1, y.val.2), by
          change ‖κ • y.val.1‖ < κ * b
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
          exact mul_lt_mul_of_pos_left y.property hκ⟩ = S.cap i y) := by
  classical
  let U := circleFamilySurgeryExterior a hρ
  have hb := ha.trans hab
  have hka := mul_pos hκ ha
  have hkab := mul_lt_mul_of_pos_left hab hκ
  choose σ hσ hR hB hOff using fun i =>
    exists_framedTube_radial_cutoff_constant_outside (B i).tube (B i).tube_source (hRad' i)
  let U' := circleFamilySurgeryExterior (κ * a) hσ
  obtain ⟨D, hD, _, hDfix⟩ := exists_framedCircleFamily_contraction A hDisj hb hκ hκ₁ hRad
  have hNorm (v : Euc (n + 1)) : ‖κ • v‖ = κ * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
  have hCoord (i : ι) (p : Circle) (v : Euc (n + 1)) (hv : ‖v‖ ≤ b) :
      D ((A i).tube (p, v)) = (B i).tube (p, κ • v) :=
    (hD i p v hv).trans (hGerm i p _ (by rw [hNorm]; exact mul_le_mul_of_nonneg_left hv hκ.le)).symm
  have hDisk (i : ι) : D '' ((A i).tube '' (univ ×ˢ closedBall (0 : Euc (n + 1)) a)) =
      (B i).tube '' (univ ×ˢ closedBall (0 : Euc (n + 1)) (κ * a)) := by
    ext x
    constructor
    · rintro ⟨_, ⟨⟨p, v⟩, ⟨_, hv⟩, rfl⟩, rfl⟩
      have hv' := mem_closedBall_zero_iff.mp hv
      refine ⟨(p, κ • v), ⟨mem_univ _, mem_closedBall_zero_iff.mpr ?_⟩,
        (hCoord i p v (hv'.trans hab.le)).symm⟩
      rw [hNorm]
      exact mul_le_mul_of_nonneg_left hv' hκ.le
    · rintro ⟨⟨p, v⟩, ⟨_, hv⟩, rfl⟩
      let w := κ⁻¹ • v
      have hw : ‖w‖ ≤ a := by
        change ‖κ⁻¹ • v‖ ≤ a
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hκ), inv_mul_le_iff₀ hκ]
        exact mem_closedBall_zero_iff.mp hv
      have he : κ • w = v := by dsimp [w]; rw [smul_smul, mul_inv_cancel₀ hκ.ne', one_smul]
      refine ⟨(A i).tube (p, w), ⟨(p, w), ⟨mem_univ _, mem_closedBall_zero_iff.mpr hw⟩, rfl⟩, ?_⟩
      rw [hCoord i p w (hw.trans hab.le), he]
  have hClosed (i : ι) := framedCircleCutoff_closedSublevel (A i) hab (ρ i) (hRadius i) (hBelow i)
  have hClosed' (i : ι) := framedCircleCutoff_closedSublevel (B i) hkab (σ i) (hR i) (hB i _ le_rfl)
  have hU (x : M) : D x ∈ U' ↔ x ∈ U := by
    change (∀ i, κ * a < σ i (D x)) ↔ ∀ i, a < ρ i x
    have hI (i : ι) : κ * a < σ i (D x) ↔ a < ρ i x := by
      rw [← not_le, ← not_le]
      change (D x ∉ {z | σ i z ≤ κ * a}) ↔ x ∉ {z | ρ i z ≤ a}
      rw [hClosed', hClosed, ← hDisk]
      exact not_congr (D.injective.mem_set_image)
    exact forall_congr' hI
  let D₀ := diffeomorphRestrictOpens D U U' hU
  let := circleSurgeryCapEuclideanChartedSpace n b
  let := circleSurgeryCapEuclideanChartedSpace n (κ * b)
  obtain ⟨E, hE⟩ := exists_circleSurgeryCap_scaling_diffeomorph n (b := b) hκ
  let f (x : U') := S.exterior (D₀.symm x)
  let g (i : ι) (y : circleSurgeryCap n (κ * b)) := S.cap i (E.symm y)
  have hf : IsLocalDiffeomorph (J n) (J n) ∞ f :=
    fun x => (D₀.symm.isLocalDiffeomorph x).comp _ _ (S.exterior_local (D₀.symm x))
  have hg (i : ι) : IsLocalDiffeomorph (J n) (J n) ∞ (g i) :=
    fun y => (E.symm.isLocalDiffeomorph y).comp _ _ (S.cap_local i (E.symm y))
  have hAnn (i : ι) (x : U) (y : circleSurgeryCap n b) :
      FramedCircleAnnulusRel (A i) a b x.val y.val ↔
        FramedCircleAnnulusRel (B i) (κ * a) (κ * b) (D₀ x).val (E y).val := by
    constructor
    · rintro ⟨r, p, q, hr, hx, hy⟩
      have hNormQ : ‖r • q.val‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha.trans hr.1), mem_sphere_zero_iff_norm.mp q.property, mul_one]
      refine ⟨κ * r, p, q, ⟨mul_lt_mul_of_pos_left hr.1 hκ, mul_lt_mul_of_pos_left hr.2 hκ⟩, ?_, ?_⟩
      · change D x.val = _
        rw [hx, hCoord i p _ (hNormQ.trans_le hr.2.le), smul_smul]
      · rw [hE, hy, smul_smul]
    · rintro ⟨r', p, q, hr', hx, hy⟩
      let r := r' / κ
      have hr : r ∈ Ioo a b := ⟨(lt_div_iff₀ hκ).mpr (by simpa only [mul_comm] using hr'.1),
        (div_lt_iff₀ hκ).mpr (by simpa only [mul_comm] using hr'.2)⟩
      have he : κ * r = r' := by dsimp [r]; field_simp
      have hNormQ : ‖r • q.val‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha.trans hr.1), mem_sphere_zero_iff_norm.mp q.property, mul_one]
      refine ⟨r, p, q, hr, ?_, ?_⟩
      · apply D.injective
        change D x.val = D ((A i).tube (p, r • q.val))
        change D x.val = _ at hx
        rw [hCoord i p _ (hNormQ.trans_le hr.2.le), smul_smul, he]
        exact hx
      · rw [hE] at hy
        apply Prod.ext
        · have h₁ := congrArg Prod.fst hy
          change κ • y.val.1 = r' • p.val at h₁
          have h₂ := congrArg (fun z : ℂ => κ⁻¹ • z) h₁
          rw [smul_smul, inv_mul_cancel₀ hκ.ne', one_smul, ← he, smul_smul, ← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul] at h₂
          exact h₂
        · have h₂ := congrArg (fun z : ℂ × sphere (0 : Euc (n + 1)) 1 => z.2) hy
          exact h₂
  let T : FramedCircleFamilySurgeryCover B (κ * a) (κ * b) U' Y :=
    { exterior := f
      cap := g
      exterior_injective := S.exterior_injective.comp D₀.symm.injective
      cap_injective := fun i => (S.cap_injective i).comp E.symm.injective
      exterior_local := hf
      cap_local := hg
      overlap := by
        intro i x y
        change S.exterior (D₀.symm x) = S.cap i (E.symm y) ↔ _
        rw [S.overlap, hAnn, D₀.apply_symm_apply, E.apply_symm_apply]
      disjoint_caps := by
        intro i j hij
        apply disjoint_left.mpr
        rintro z ⟨x, rfl⟩ ⟨y, hy⟩
        exact disjoint_left.mp (S.disjoint_caps hij) (mem_range_self (E.symm x)) ⟨E.symm y, hy⟩
      cover := by
        intro z
        rcases S.cover z with ⟨x, rfl⟩ | hz
        · exact Or.inl ⟨D₀ x, congrArg S.exterior (D₀.symm_apply_apply x)⟩
        · obtain ⟨i, y, rfl⟩ := mem_iUnion.mp hz
          exact Or.inr (mem_iUnion.mpr ⟨i, E y, congrArg (S.cap i) (E.symm_apply_apply y)⟩) }
  refine ⟨σ, hσ, hR, hB, hOff, T, D, hDfix, ?_, fun i y => ?_⟩
  · intro x z hz
    have he : z = D₀ x := Subtype.ext hz
    change S.exterior (D₀.symm z) = S.exterior x
    rw [he, D₀.symm_apply_apply]
  · change S.cap i (E.symm _) = S.cap i y
    rw [show (⟨(κ • y.val.1, y.val.2), _⟩ : circleSurgeryCap n (κ * b)) = E y from Subtype.ext (hE y).symm,
      E.symm_apply_apply]

end

end Uniruledness.AbelianCover
