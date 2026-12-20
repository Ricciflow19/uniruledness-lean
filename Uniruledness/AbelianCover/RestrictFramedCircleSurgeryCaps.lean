import Uniruledness.AbelianCover.FramedCircleFamilySurgeryCover
import Uniruledness.AbelianCover.FramedCircleCapScaling

/-! The outer boundary of a surgery cap is a coordinate choice.
It can be restricted toward the same inner radius without changing
the covered manifold. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev H (n : ℕ) := J (Euc (n + 2))
private abbrev Sphere (n : ℕ) := sphere (0 : Euc (n + 1)) 1

local instance restrictedCapSphereDimension (n : ℕ) : Fact (finrank ℝ (Euc (n + 1)) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The inclusion of a smaller circle surgery cap into a larger cap
is a smooth open embedding in their standard Euclidean atlases. -/
theorem circleSurgeryCap_inclusion_isLocalDiffeomorph (n : ℕ) {b' b : ℝ} (hb : b' ≤ b) :
    letI := circleSurgeryCapEuclideanChartedSpace n b'
    letI := circleSurgeryCapEuclideanChartedSpace n b
    IsLocalDiffeomorph (H n) (H n) ∞ (fun x : circleSurgeryCap n b' =>
      (⟨x.val, x.property.trans_le hb⟩ : circleSurgeryCap n b)) := by
  let P := circleSurgeryCap n b'
  let Q := circleSurgeryCap n b
  let : ChartedSpace (ℂ × Euc n) P := inferInstanceAs (ChartedSpace (ModelProd ℂ (Euc n)) P)
  let : ChartedSpace (ℂ × Euc n) Q := inferInstanceAs (ChartedSpace (ModelProd ℂ (Euc n)) Q)
  have hModel : (J ℂ).prod (𝓡 n) = J (ℂ × Euc n) := modelWithCornersSelf_prod.symm
  let : IsManifold (J (ℂ × Euc n)) ∞ P := by
    rw [← hModel]
    change IsManifold ((J ℂ).prod (𝓡 n)) ∞ (circleSurgeryCap n b')
    infer_instance
  let : IsManifold (J (ℂ × Euc n)) ∞ Q := by
    rw [← hModel]
    change IsManifold ((J ℂ).prod (𝓡 n)) ∞ (circleSurgeryCap n b)
    infer_instance
  let f (x : P) : Q := ⟨x.val, x.property.trans_le hb⟩
  have hf₀ : IsLocalDiffeomorph ((J ℂ).prod (𝓡 n)) ((J ℂ).prod (𝓡 n)) ∞ f :=
    isLocalDiffeomorph_to_opens (isLocalDiffeomorph_opensInclusion (I := (J ℂ).prod (𝓡 n)) P) Q
      (fun x => (f x).property)
  have hf : IsLocalDiffeomorph (J (ℂ × Euc n)) (J (ℂ × Euc n)) ∞ f := by
    rw [← hModel]
    exact hf₀
  let L := circleSurgeryCapModelCoordinates n
  let D₀ := diffeomorphToRealLinearChartedSpace (M := P) (n := ∞) L
  let D₁ := diffeomorphToRealLinearChartedSpace (M := Q) (n := ∞) L
  let := circleSurgeryCapEuclideanChartedSpace n b'
  let := circleSurgeryCapEuclideanChartedSpace n b
  have he : (fun x : P => (⟨x.val, x.property.trans_le hb⟩ : Q)) = D₁ ∘ f ∘ D₀.symm := rfl
  rw [he]
  intro x
  exact ((D₀.symm.isLocalDiffeomorph x).comp _ _ (hf (D₀.symm x))).comp _ _ (D₁.isLocalDiffeomorph _)

variable {M Y ι : Type} [Finite ι] [TopologicalSpace M] [TopologicalSpace Y]
  {n : ℕ} [ChartedSpace (Euc (n + 2)) M] [ChartedSpace (Euc (n + 2)) Y]

set_option maxHeartbeats 8000000 in
/-- Restricting every actual cap to any common smaller outer radius
above the original inner radius preserves the precisely covered
final manifold. The original exterior is unchanged. -/
theorem FramedCircleFamilySurgeryCover.exists_restricted_caps
    {A : ι → FramedInteriorCircleTube (H n) M (n + 1)}
    {a b b' : ℝ} (ha : 0 < a) (hab' : a < b') (hb' : b' ≤ b)
    {ρ : ι → M → ℝ} {hρ : ∀ i, Continuous (ρ i)}
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (hDisj : Pairwise (fun i j => Disjoint (A i).tube.target (A j).tube.target))
    (hRad : ∀ i, b < (A i).radius)
    (hRadius : ∀ i p v, ‖v‖ ≤ b → ρ i ((A i).tube (p, v)) = ‖v‖)
    (hBelow : ∀ i t, t ≤ b → ρ i ⁻¹' Iio t = (A i).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) t))
    (hOff : ∀ i, EqOn (ρ i) (fun _ => b) (A i).tube.targetᶜ) :
    ∃ (σ : ι → M → ℝ) (hσ : ∀ i, Continuous (σ i)),
      (∀ i p v, ‖v‖ ≤ b' → σ i ((A i).tube (p, v)) = ‖v‖) ∧
      (∀ i t, t ≤ b' → σ i ⁻¹' Iio t = (A i).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) t)) ∧
      (∀ i, EqOn (σ i) (fun _ => b') (A i).tube.targetᶜ) ∧
      ∃ T : FramedCircleFamilySurgeryCover A a b' (circleFamilySurgeryExterior a hσ) Y,
        (∀ i y, T.cap i y = S.cap i ⟨y.val, y.property.trans_le hb'⟩) ∧
        ∀ (x : circleFamilySurgeryExterior a hρ) (z : circleFamilySurgeryExterior a hσ),
          x.val = z.val → S.exterior x = T.exterior z := by
  let σ (i : ι) (x : M) := min b' (ρ i x)
  have hσ (i : ι) : Continuous (σ i) := continuous_const.min (hρ i)
  have hU : circleFamilySurgeryExterior a hσ = circleFamilySurgeryExterior a hρ := by
    ext x
    change (∀ i, a < min b' (ρ i x)) ↔ ∀ i, a < ρ i x
    simp only [lt_min_iff, hab', true_and]
  have hRadius' (i : ι) (p : Circle) (v : Euc (n + 1)) (hv : ‖v‖ ≤ b') :
      σ i ((A i).tube (p, v)) = ‖v‖ := by
    change min b' (ρ i ((A i).tube (p, v))) = _
    rw [hRadius i p v (hv.trans hb'), min_eq_right hv]
  have hBelow' (i : ι) (t : ℝ) (ht : t ≤ b') :
      σ i ⁻¹' Iio t = (A i).tube '' (univ ×ˢ ball 0 t) := by
    rw [← hBelow i t (ht.trans hb')]
    ext x
    change min b' (ρ i x) < t ↔ ρ i x < t
    simp [min_lt_iff, not_lt_of_ge ht]
  have hOff' (i : ι) : EqOn (σ i) (fun _ => b') (A i).tube.targetᶜ := by
    intro x hx
    change min b' (ρ i x) = b'
    rw [hOff i hx, min_eq_left hb']
  refine ⟨σ, hσ, hRadius', hBelow', hOff', ?_⟩
  let := circleSurgeryCapEuclideanChartedSpace n b'
  let := circleSurgeryCapEuclideanChartedSpace n b
  let U := circleFamilySurgeryExterior a hρ
  let U' := circleFamilySurgeryExterior a hσ
  let D := diffeomorphRestrictOpens (Diffeomorph.refl (H n) M ∞) U' U (fun x => by
    change x ∈ circleFamilySurgeryExterior a hρ ↔ x ∈ circleFamilySurgeryExterior a hσ
    rw [hU])
  let E (y : circleSurgeryCap n b') : circleSurgeryCap n b := ⟨y.val, y.property.trans_le hb'⟩
  have hE : IsLocalDiffeomorph (H n) (H n) ∞ E := circleSurgeryCap_inclusion_isLocalDiffeomorph n hb'
  have hEI : Injective E := fun _ _ h => Subtype.ext (congrArg (Subtype.val : circleSurgeryCap n b → _) h)
  let T : FramedCircleFamilySurgeryCover A a b' U' Y :=
    { exterior := S.exterior ∘ D
      cap := fun i y => S.cap i (E y)
      exterior_injective := S.exterior_injective.comp D.injective
      cap_injective := fun i => (S.cap_injective i).comp hEI
      exterior_local := fun x => (D.isLocalDiffeomorph x).comp _ _ (S.exterior_local _)
      cap_local := fun i y => (hE y).comp _ _ (S.cap_local i _)
      overlap := by
        intro i x y
        change S.exterior (D x) = S.cap i (E y) ↔ _
        rw [S.overlap]
        constructor
        · rintro ⟨r, p, q, hr, hx, hy⟩
          have hNorm : ‖r • p.val‖ = r := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha.trans hr.1), mem_sphere_zero_iff_norm.mp p.property, mul_one]
          have hyb := y.property
          change ‖(E y).val.1‖ < b' at hyb
          rw [hy, hNorm] at hyb
          exact ⟨r, p, q, ⟨hr.1, hyb⟩, hx, hy⟩
        · rintro ⟨r, p, q, hr, hx, hy⟩
          exact ⟨r, p, q, ⟨hr.1, hr.2.trans_le hb'⟩, hx, hy⟩
      disjoint_caps := by
        intro i j hij
        apply disjoint_left.mpr
        rintro z ⟨x, rfl⟩ ⟨y, hy⟩
        exact disjoint_left.mp (S.disjoint_caps hij) (mem_range_self (E x)) ⟨E y, hy⟩
      cover := by
        intro z
        rcases S.cover z with ⟨x, rfl⟩ | hz
        · exact Or.inl ⟨D.symm x, congrArg S.exterior (D.apply_symm_apply x)⟩
        · obtain ⟨i, y, rfl⟩ := mem_iUnion.mp hz
          by_cases hy : ‖y.val.1‖ < b'
          · exact Or.inr (mem_iUnion.mpr ⟨i, ⟨y.val, hy⟩, rfl⟩)
          · let r := ‖y.val.1‖
            have hr : r ∈ Ioo a b := ⟨hab'.trans_le (le_of_not_gt hy), y.property⟩
            have hPos := ha.trans hr.1
            let p : Circle := ⟨r⁻¹ • y.val.1, mem_sphere_zero_iff_norm.mpr (by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hPos)]
              exact inv_mul_cancel₀ hPos.ne')⟩
            let q := y.val.2
            have hNorm : ‖r • q.val‖ = r := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hPos, mem_sphere_zero_iff_norm.mp q.property, mul_one]
            have hSrc : (p, r • q.val) ∈ (A i).tube.source := (A i).tube_source.symm ▸
              ⟨mem_univ _, mem_ball_zero_iff.mpr (hNorm.trans_lt (hr.2.trans (hRad i)))⟩
            let x₀ := (A i).tube (p, r • q.val)
            have hKeep : ∀ j, a < ρ j x₀ := by
              intro j
              by_cases he : j = i
              · subst j
                change a < ρ i ((A i).tube (p, r • q.val))
                rw [hRadius i p _ (hNorm.trans_le hr.2.le), hNorm]
                exact hr.1
              · rw [hOff j (fun h => disjoint_left.mp (hDisj (Ne.symm he)) ((A i).tube.map_source hSrc) h)]
                exact hab'.trans_le hb'
            let x : U := ⟨x₀, hKeep⟩
            have hY : y.val = (r • p.val, q) := by
              apply Prod.ext
              · change y.val.1 = r • (r⁻¹ • y.val.1)
                rw [smul_smul, mul_inv_cancel₀ hPos.ne', one_smul]
              · rfl
            exact Or.inl ⟨D.symm x, (congrArg S.exterior (D.apply_symm_apply x)).trans
              ((S.overlap i x y).mpr ⟨r, p, q, hr, rfl, hY⟩)⟩ }
  refine ⟨T, fun _ _ => rfl, fun x z hz => ?_⟩
  exact congrArg S.exterior (Subtype.ext hz : x = D z)

end

end Uniruledness.AbelianCover
