import Uniruledness.AbelianCover.MorseSurgeryTransition
import Uniruledness.AbelianCover.OpenOverlapDiffeomorphism
import Uniruledness.AbelianCover.OpenSubsetLocalDiffeomorph
import Uniruledness.AbelianCover.RiemannianProductSelfModel
import Uniruledness.AbelianCover.RegularLevelLocalMaps

/-! Identify a single Morse surgery gluing with the actual upper regular level. -/

namespace Uniruledness.AbelianCover

open Function Metric Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

variable {I M E V : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} [Fact (Module.finrank ℝ V = n + 1)]
  {f : M → ℝ} {a b t r₁ r₂ : ℝ} {d : ℕ}

private abbrev Sphere (F : Type*) [NormedAddCommGroup F] := sphere (0 : F) 1
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Model (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev LevelModel (d : ℕ) := Model (Fin d → ℝ)

private abbrev upperHandle (r : ℝ) : Opens (E × Sphere V) :=
  ⟨{z | ‖z.1‖ < r}, isOpen_lt continuous_fst.norm continuous_const⟩

set_option maxHeartbeats 4500000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- If the two Morse levels have the prescribed exterior and annular
identifications, attaching the standard upper handle to the lower
exterior gives a manifold diffeomorphic to the actual upper level. -/
theorem exists_morseSurgeryGlue_diffeomorph
    (A : RegularLevelAtlas (I := I) f a d) (B : RegularLevelAtlas (I := I) f b d)
    (ρ : M → ℝ) (hρ : Continuous ρ) (hr₁ : 0 < r₁) (hr₂ : r₁ < r₂)
    (D : M ≃ₘ^∞⟮Model (I → ℝ), Model (I → ℝ)⟯ M)
    (hExt : ∀ x, f x = a ∧ morseSurgeryRadius t r₁ < ρ x ↔ f (D x) = b ∧ morseSurgeryRadius t r₁ < ρ (D x))
    (L : (E × Euc n) ≃L[ℝ] (Fin d → ℝ))
    (T : OpenPartialHomeomorph (Sphere E × V) {x // f x = a})
    (H : OpenPartialHomeomorph (E × Sphere V) {x // f x = b})
    (hHS : H.source = ball (0 : E) r₂ ×ˢ univ)
    (hHT : H.target = {x | ρ x.1 < morseSurgeryRadius t r₂})
    (hRadH : ∀ z ∈ H.source, ρ (H z).1 = morseSurgeryRadius t ‖z.1‖)
    (hMatch : ∀ r ∈ Ioo r₁ r₂, ∀ (p : Sphere E) (q : Sphere V),
      D (T (p, r • (q : V))).1 = (H (r • (p : E), q)).1)
    (U : Opens {x // f x = a}) (hU : ∀ x : {x // f x = a}, x ∈ U ↔ morseSurgeryRadius t r₁ < ρ x.1)
    (e : OpenPartialHomeomorph U (upperHandle (E := E) (V := V) r₂))
    (hET : e.target = {z | r₁ < ‖z.1.1‖})
    (hAnnulus : ∀ x ∈ e.source, ∃ (r : ℝ) (p : Sphere E) (q : Sphere V),
      r ∈ Ioo r₁ r₂ ∧ x.1 = T (p, r • (q : V)) ∧ (e x).1 = (r • (p : E), q)) :
    letI := A.chartedSpace
    letI := B.chartedSpace
    let K := upperHandle (E := E) (V := V) r₂
    letI : ChartedSpace (E × Euc n) (E × Sphere V) := productSelfChartedSpace
    letI : ChartedSpace (Fin d → ℝ) K := realLinearChartedSpace (E := E × Euc n) (M := K) L
    ∀ (hH : ContMDiffOn ((Model E).prod (𝓡 n)) (LevelModel d) ∞ H H.source)
      (hHi : ContMDiffOn (LevelModel d) ((Model E).prod (𝓡 n)) ∞ H.symm H.target)
      (he : ContMDiffOn (LevelModel d) (LevelModel d) ∞ e e.source)
      (hei : ContMDiffOn (LevelModel d) (LevelModel d) ∞ e.symm e.target),
      letI := openOverlapChartedSpace (E := Fin d → ℝ) e
      ∃ Q : OpenOverlapGlue e ≃ₘ^∞⟮LevelModel d, LevelModel d⟯ {x // f x = b},
        (∀ x : U, (Q (openOverlapGlueInl e x)).1 = D x.1.1) ∧
        ∀ y : K, Q (openOverlapGlueInr e y) = H y.1 := by
  let := A.chartedSpace
  let := A.isManifold
  let := B.chartedSpace
  let := B.isManifold
  let K := upperHandle (E := E) (V := V) r₂
  let : ChartedSpace (E × Euc n) (E × Sphere V) := productSelfChartedSpace
  let : IsManifold (Model (E × Euc n)) ω (E × Sphere V) := productSelf_isManifold
  let : ChartedSpace (Fin d → ℝ) K := realLinearChartedSpace (E := E × Euc n) (M := K) L
  let := realLinearChartedSpace_isManifold (E := E × Euc n) (M := K) (n := ∞) L
  intro K₀ hH hHi he hei
  let W : Opens {x // f x = b} :=
    ⟨{x | morseSurgeryRadius t r₁ < ρ x.1}, isOpen_lt continuous_const (hρ.comp continuous_subtype_val)⟩
  have hUW (x : U) : ∃ y : W, y.1.1 = D x.1.1 := by
    have hx := (hExt x.1.1).mp ⟨x.1.2, (hU x.1).mp x.2⟩
    exact ⟨⟨⟨D x.1.1, hx.1⟩, hx.2⟩, rfl⟩
  have hWU (y : W) : ∃ x : U, y.1.1 = D x.1.1 := by
    have hDy : D (D.symm y.1.1) = y.1.1 := D.right_inv _
    have hy := (hExt (D.symm y.1.1)).mpr (hDy.symm ▸ ⟨y.1.2, y.2⟩)
    exact ⟨⟨⟨D.symm y.1.1, hy.1⟩, (hU _).mpr hy.2⟩, hDy.symm⟩
  let D₀ := A.restrictOpenDiffeomorph B U W D hUW hWU
  let j : U → {x // f x = b} := Subtype.val ∘ D₀
  let k (y : K) : {x // f x = b} := H y.1
  have hJ (x : U) : (j x).1 = D x.1.1 := A.restrictOpenDiffeomorph_apply B U W D hUW hWU x
  have hKSource (y : K) : y.1 ∈ H.source := by
    rw [hHS]
    exact ⟨mem_ball_zero_iff.mpr y.2, mem_univ _⟩
  have hJInj : Injective j := Subtype.val_injective.comp D₀.injective
  have hKInj : Injective k := fun x y h => Subtype.ext (H.injOn (hKSource x) (hKSource y) h)
  have hJD : IsLocalDiffeomorph (LevelModel d) (LevelModel d) ∞ j :=
    isLocalDiffeomorph_inclusion_comp_diffeomorph W D₀
  have hKD : IsLocalDiffeomorph (LevelModel d) (LevelModel d) ∞ k := by
    have hH' : ContMDiffOn (Model (E × Euc n)) (LevelModel d) ∞ H H.source := by
      rw [show Model (E × Euc n) = (Model E).prod (𝓡 n) from modelWithCornersSelf_prod]
      exact hH
    have hHi' : ContMDiffOn (LevelModel d) (Model (E × Euc n)) ∞ H.symm H.target := by
      rw [show Model (E × Euc n) = (Model E).prod (𝓡 n) from modelWithCornersSelf_prod]
      exact hHi
    have hD : IsLocalDiffeomorph (Model (E × Euc n)) (LevelModel d) ∞ k :=
      isLocalDiffeomorph_openPartialHomeomorph_on_opens H hH' hHi' K (fun y hy => hKSource ⟨y, hy⟩)
    exact isLocalDiffeomorph_realLinearChartedSpace_source (E := E × Euc n) (P := K) L k hD
  have hGlue (x : U) (hx : x ∈ e.source) : j x = k (e x) := by
    obtain ⟨r, p, q, hr, hxT, hyH⟩ := hAnnulus x hx
    apply Subtype.ext
    rw [hJ, show (k (e x)).1 = (H (e x).1).1 from rfl, hyH, hxT]
    exact hMatch r hr p q
  have hRel (x : U) (y : K) : j x = k y ↔ x ∈ e.source ∧ e x = y := by
    refine ⟨fun h => ?_, ?_⟩
    · have hE : morseSurgeryRadius t r₁ < ρ (k y).1 := by
        rw [← h]
        exact (D₀ x).2
      have hRad := hRadH y.1 (hKSource y)
      change ρ (k y).1 = _ at hRad
      rw [hRad] at hE
      have hyR : r₁ < ‖y.1.1‖ := by
        by_contra! h
        exact hE.not_ge ((morseSurgeryRadius_strictMonoOn t).monotoneOn (norm_nonneg _) hr₁.le h)
      have hy : y ∈ e.target := by rw [hET]; exact hyR
      have hxs := e.map_target hy
      have hxy := hGlue (e.symm y) hxs
      rw [e.right_inv hy] at hxy
      have heq := hJInj (h.trans hxy.symm)
      rw [heq]
      exact ⟨hxs, e.right_inv hy⟩
    · rintro ⟨hx, rfl⟩
      exact hGlue x hx
  have hCover (z : {x // f x = b}) : z ∈ range j ∪ range k := by
    by_cases hz : morseSurgeryRadius t r₁ < ρ z.1
    · obtain ⟨x, hx⟩ := D₀.surjective ⟨z, hz⟩
      exact Or.inl ⟨x, congrArg Subtype.val hx⟩
    · have hRR := morseSurgeryRadius_strictMonoOn t hr₁.le (hr₁.trans hr₂).le hr₂
      have hZ : z ∈ H.target := by
        rw [hHT]
        exact (le_of_not_gt hz).trans_lt hRR
      have hx : H.symm z ∈ H.source := H.map_target hZ
      rw [hHS] at hx
      exact Or.inr ⟨⟨H.symm z, mem_ball_zero_iff.mp hx.1⟩, H.right_inv hZ⟩
  obtain ⟨Q, hQl, hQr⟩ :=
    exists_openOverlapGlue_diffeomorph_of_open_cover e he hei j k hJInj hKInj hJD hKD hRel hCover
  exact ⟨Q, fun x => (congrArg Subtype.val (hQl x)).trans (hJ x), hQr⟩

end

end Uniruledness.AbelianCover
