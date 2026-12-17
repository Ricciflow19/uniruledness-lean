import Uniruledness.AbelianCover.SimultaneousMorseSurgeryTransition
import Uniruledness.AbelianCover.MorseSurgeryGluing
import Uniruledness.AbelianCover.SigmaManifoldAtlas
import Uniruledness.AbelianCover.CanonicalSmoothOpenOverlap

/-! The simultaneous transition realizes the upper level as the
lower exterior with the disjoint family of standard caps attached. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

variable {ι I M E V : Type} [Nonempty ι] [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} [Fact (Module.finrank ℝ V = n + 1)]
  {f : M → ℝ} {a b t r₁ r₂ r₃ : ℝ} {d : ℕ}

private abbrev Sphere (F : Type) [NormedAddCommGroup F] := sphere (0 : F) 1
private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Model (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev LevelModel (d : ℕ) := Model (Fin d → ℝ)
private abbrev Cap (E V : Type) [NormedAddCommGroup E] [NormedAddCommGroup V] (r : ℝ) :
    Opens (E × Sphere V) := ⟨{z | ‖z.1‖ < r}, isOpen_lt continuous_fst.norm continuous_const⟩

set_option maxHeartbeats 12400000 in
set_option synthInstance.maxHeartbeats 230000 in
/-- With disjoint upper cap images and the exact sphere exchange
on each collar, the upper level is diffeomorphic to simultaneous
framed surgery on the lower level. The gluing map uses the actual
lower tube coordinates on every annulus. -/
theorem exists_simultaneousFramedSurgery_realizes_morseTransition
    (A : RegularLevelAtlas (I := I) f a d) (B : RegularLevelAtlas (I := I) f b d)
    (ρ : M → ℝ) (hρ : Continuous ρ) (hr₁ : 0 < r₁) (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (D : M ≃ₘ^∞⟮Model (I → ℝ), Model (I → ℝ)⟯ M)
    (hExt : ∀ x, f x = a ∧ morseSurgeryRadius t r₁ < ρ x ↔
      f (D x) = b ∧ morseSurgeryRadius t r₁ < ρ (D x))
    (L : (E × Euc n) ≃L[ℝ] (Fin d → ℝ))
    (p₀ : Sphere E) (q₀ : Sphere V)
    (T : ι → OpenPartialHomeomorph (Sphere E × V) {x // f x = a})
    (H : ι → OpenPartialHomeomorph (E × Sphere V) {x // f x = b})
    (hTS : ∀ i, (T i).source = univ ×ˢ ball (0 : V) r₃)
    (hHS : ∀ i, (H i).source = ball (0 : E) r₂ ×ˢ univ)
    (hDisj : Pairwise fun i j => Disjoint (H i).target (H j).target)
    (hCover : ∀ x : {x // f x = b}, ρ x.val ≤ morseSurgeryRadius t r₁ → ∃ i, x ∈ (H i).target)
    (hRadT : ∀ i z, z ∈ (T i).source → ρ (T i z).val = morseSurgeryRadius t ‖z.2‖)
    (hRadH : ∀ i z, z ∈ (H i).source → ρ (H i z).val = morseSurgeryRadius t ‖z.1‖)
    (hMatch : ∀ i r, r ∈ Ioo r₁ r₂ → ∀ (p : Sphere E) (q : Sphere V),
      D (T i (p, r • (q : V))).val = (H i (r • (p : E), q)).val) :
    letI := A.chartedSpace
    letI := A.isManifold
    letI := B.chartedSpace
    letI := B.isManifold
    ∀ (_ : ∀ i, ContMDiffOn ((Model E).prod (𝓡 n)) (LevelModel d) ∞ (H i) (H i).source)
      (_ : ∀ i, ContMDiffOn (LevelModel d) ((Model E).prod (𝓡 n)) ∞ (H i).symm (H i).target),
      let U : Opens {x // f x = a} :=
        ⟨{x | morseSurgeryRadius t r₁ < ρ x.val}, isOpen_lt continuous_const (hρ.comp continuous_subtype_val)⟩
      let K := Cap E V r₂
      let N := Σ _ : ι, K
      letI : ChartedSpace (E × Euc n) (E × Sphere V) := productSelfChartedSpace
      letI : IsManifold (Model (E × Euc n)) ω (E × Sphere V) := productSelf_isManifold
      letI : ChartedSpace (Fin d → ℝ) K := realLinearChartedSpace (E := E × Euc n) (M := K) L
      letI := realLinearChartedSpace_isManifold (E := E × Euc n) (M := K) (n := ∞) L
      letI : ChartedSpace (Fin d → ℝ) N := sigmaManifoldChartedSpace
      letI : IsManifold (LevelModel d) ∞ N := sigmaManifold_isManifold
      ∃ e : OpenPartialHomeomorph U N,
        (∀ (x : U) (i : ι) (y : K), x ∈ e.source ∧ e x = ⟨i, y⟩ ↔
          ∃ r : ℝ, ∃ p : Sphere E, ∃ q : Sphere V,
            r ∈ Ioo r₁ r₂ ∧ x.val = T i (p, r • (q : V)) ∧ y.val = (r • (p : E), q)) ∧
        (∀ y : N, y ∈ e.target ↔ r₁ < ‖y.2.val.1‖) ∧
        ∃ (he : ContMDiffOn (LevelModel d) (LevelModel d) ∞ e e.source)
          (hei : ContMDiffOn (LevelModel d) (LevelModel d) ∞ e.symm e.target),
          letI := openOverlapChartedSpace (E := Fin d → ℝ) e
          letI := openOverlapGlue_isManifold e he hei
          ∃ Q : OpenOverlapGlue e ≃ₘ^∞⟮LevelModel d, LevelModel d⟯ {x // f x = b},
            (∀ x : U, (Q (openOverlapGlueInl e x)).val = D x.val.val) ∧
            ∀ (i : ι) (y : K), Q (openOverlapGlueInr e ⟨i, y⟩) = H i y.val := by
  let := A.chartedSpace
  let := A.isManifold
  let := B.chartedSpace
  let := B.isManifold
  intro hH hHi U K N
  let : ChartedSpace (E × Euc n) (E × Sphere V) := productSelfChartedSpace
  let : IsManifold (Model (E × Euc n)) ω (E × Sphere V) := productSelf_isManifold
  let : ChartedSpace (Fin d → ℝ) K := realLinearChartedSpace (E := E × Euc n) (M := K) L
  let := realLinearChartedSpace_isManifold (E := E × Euc n) (M := K) (n := ∞) L
  let : ChartedSpace (Fin d → ℝ) N := sigmaManifoldChartedSpace
  let : IsManifold (LevelModel d) ∞ N := sigmaManifold_isManifold
  let W : Opens {x // f x = b} :=
    ⟨{x | morseSurgeryRadius t r₁ < ρ x.val}, isOpen_lt continuous_const (hρ.comp continuous_subtype_val)⟩
  have hUW (x : U) : ∃ y : W, y.val.val = D x.val.val := by
    have hx := (hExt x.val.val).mp ⟨x.val.property, x.property⟩
    exact ⟨⟨⟨D x.val.val, hx.1⟩, hx.2⟩, rfl⟩
  have hWU (y : W) : ∃ x : U, y.val.val = D x.val.val := by
    have hDy : D (D.symm y.val.val) = y.val.val := D.right_inv _
    have hy := (hExt (D.symm y.val.val)).mpr (hDy.symm ▸ ⟨y.val.property, y.property⟩)
    exact ⟨⟨⟨D.symm y.val.val, hy.1⟩, hy.2⟩, hDy.symm⟩
  let D₀ := A.restrictOpenDiffeomorph B U W D hUW hWU
  let j : U → {x // f x = b} := Subtype.val ∘ D₀
  let k (y : N) : {x // f x = b} := H y.1 y.2.val
  have hJ (x : U) : (j x).val = D x.val.val := A.restrictOpenDiffeomorph_apply B U W D hUW hWU x
  have hKSource (i : ι) (y : K) : y.val ∈ (H i).source := by
    rw [hHS i]
    exact ⟨mem_ball_zero_iff.mpr y.property, mem_univ _⟩
  have hJInj : Injective j := Subtype.val_injective.comp D₀.injective
  have hKInj : Injective k := by
    rintro ⟨i, y⟩ ⟨j, z⟩ h
    change H i y.val = H j z.val at h
    have hi := (H i).map_source (hKSource i y)
    have hj := (H j).map_source (hKSource j z)
    have hij : i = j := by
      by_contra hn
      exact Set.disjoint_left.mp (hDisj hn) hi (h.symm ▸ hj)
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext ((H i).injOn (hKSource i y) (hKSource i z) h))
  have hJD : IsLocalDiffeomorph (LevelModel d) (LevelModel d) ∞ j :=
    isLocalDiffeomorph_inclusion_comp_diffeomorph W D₀
  have hKD : IsLocalDiffeomorph (LevelModel d) (LevelModel d) ∞ k := by
    apply sigmaManifold_isLocalDiffeomorph_of_pieces
    intro i
    have hH' : ContMDiffOn (Model (E × Euc n)) (LevelModel d) ∞ (H i) (H i).source := by
      rw [show Model (E × Euc n) = (Model E).prod (𝓡 n) from modelWithCornersSelf_prod]
      exact hH i
    have hHi' : ContMDiffOn (LevelModel d) (Model (E × Euc n)) ∞ (H i).symm (H i).target := by
      rw [show Model (E × Euc n) = (Model E).prod (𝓡 n) from modelWithCornersSelf_prod]
      exact hHi i
    have hD : IsLocalDiffeomorph (Model (E × Euc n)) (LevelModel d) ∞ (fun y : K => H i y.val) :=
      isLocalDiffeomorph_openPartialHomeomorph_on_opens (H i) hH' hHi' K fun y hy => hKSource i ⟨y, hy⟩
    exact isLocalDiffeomorph_realLinearChartedSpace_source (E := E × Euc n) (P := K) L _ hD
  have hCover' (z : {x // f x = b}) : z ∈ range j ∪ range k := by
    by_cases hz : morseSurgeryRadius t r₁ < ρ z.val
    · obtain ⟨x, hx⟩ := D₀.surjective ⟨z, hz⟩
      exact Or.inl ⟨x, congrArg Subtype.val hx⟩
    · obtain ⟨i, hZ⟩ := hCover z (le_of_not_gt hz)
      have hx := (H i).map_target hZ
      rw [hHS i] at hx
      exact Or.inr ⟨⟨i, (H i).symm z, mem_ball_zero_iff.mp hx.1⟩, (H i).right_inv hZ⟩
  have hSource i {r : ℝ} (hr : r ∈ Ioo r₁ r₂) (p : Sphere E) (q : Sphere V) :
      (p, r • (q : V)) ∈ (T i).source := by
    rw [hTS i]
    refine ⟨mem_univ _, mem_ball_zero_iff.mpr ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr₁.trans hr.1), mem_sphere_zero_iff_norm.mp q.property, mul_one]
    exact hr.2.trans h23
  have hTubeExterior i {r : ℝ} (hr : r ∈ Ioo r₁ r₂) (p : Sphere E) (q : Sphere V) :
      T i (p, r • (q : V)) ∈ U := by
    change morseSurgeryRadius t r₁ < ρ (T i (p, r • (q : V))).val
    rw [hRadT i _ (hSource i hr p q), norm_smul, Real.norm_eq_abs, abs_of_pos (hr₁.trans hr.1),
      mem_sphere_zero_iff_norm.mp q.property, mul_one]
    exact morseSurgeryRadius_strictMonoOn t hr₁.le (hr₁.trans hr.1).le hr.1
  let i₀ : ι := Classical.choice inferInstance
  let r₀ := (r₁ + r₂) / 2
  have hr₀ : r₀ ∈ Ioo r₁ r₂ := ⟨by dsimp [r₀]; linarith, by dsimp [r₀]; linarith⟩
  let : Nonempty U := ⟨⟨T i₀ (p₀, r₀ • (q₀ : V)), hTubeExterior i₀ hr₀ p₀ q₀⟩⟩
  let : Nonempty N := ⟨⟨i₀, (0, q₀), by
    change ‖(0 : E)‖ < r₂
    simpa using hr₁.trans h12⟩⟩
  obtain ⟨e, _, hTarget, hRel, he, hei, Q, hQl, hQr⟩ :=
    exists_openOverlapGlue_diffeomorph_of_covering_local_diffeomorphs j k hJInj hKInj hJD hKD hCover'
  have hRadius (i : ι) (y : K) : ρ (k ⟨i, y⟩).val = morseSurgeryRadius t ‖y.val.1‖ :=
    hRadH i y.val (hKSource i y)
  have hTgt (y : N) : y ∈ e.target ↔ r₁ < ‖y.2.val.1‖ := by
    rw [hTarget]
    change k y ∈ range j ↔ _
    constructor
    · rintro ⟨x, hx⟩
      have hX : morseSurgeryRadius t r₁ < ρ (k y).val := hx ▸ (D₀ x).property
      rw [show ρ (k y).val = _ from hRadius y.1 y.2] at hX
      by_contra! h
      exact hX.not_ge ((morseSurgeryRadius_strictMonoOn t).monotoneOn (norm_nonneg _) hr₁.le h)
    · intro h
      have hW : k y ∈ W := by
        change morseSurgeryRadius t r₁ < ρ (k y).val
        rw [show ρ (k y).val = _ from hRadius y.1 y.2]
        exact morseSurgeryRadius_strictMonoOn t hr₁.le (hr₁.trans h).le h
      obtain ⟨x, hx⟩ := D₀.surjective ⟨k y, hW⟩
      exact ⟨x, congrArg Subtype.val hx⟩
  refine ⟨e, ?_, hTgt, he, hei, Q, fun x => (congrArg Subtype.val (hQl x)).trans (hJ x),
    fun i y => hQr ⟨i, y⟩⟩
  intro x i y
  rw [← hRel]
  constructor
  · intro h
    let r := ‖y.val.1‖
    obtain ⟨hXS, hEX⟩ := (hRel x ⟨i, y⟩).mp h
    have hYT := e.map_source hXS
    rw [hEX] at hYT
    have hR₁ := (hTgt ⟨i, y⟩).mp hYT
    have hr : r ∈ Ioo r₁ r₂ := ⟨hR₁, y.property⟩
    have hPos : 0 < r := hr₁.trans hr.1
    let p : Sphere E := ⟨r⁻¹ • y.val.1, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hPos)]
      exact inv_mul_cancel₀ hPos.ne')⟩
    let q := y.val.2
    have hy : y.val = (r • (p : E), q) := by
      apply Prod.ext
      · change y.val.1 = r • (r⁻¹ • y.val.1)
        rw [smul_smul, mul_inv_cancel₀ hPos.ne', one_smul]
      · rfl
    let x' : U := ⟨T i (p, r • (q : V)), hTubeExterior i hr p q⟩
    have hj : j x' = k ⟨i, y⟩ := by
      apply Subtype.ext
      rw [hJ x']
      change D (T i (p, r • (q : V))).val = (H i y.val).val
      rw [hy]
      exact hMatch i r hr p q
    exact ⟨r, p, q, hr, congrArg Subtype.val (hJInj (h.trans hj.symm)), hy⟩
  · rintro ⟨r, p, q, hr, hx, hy⟩
    apply Subtype.ext
    rw [hJ]
    change D x.val.val = (H i y.val).val
    rw [hx, hy]
    exact hMatch i r hr p q

end

end Uniruledness.AbelianCover
