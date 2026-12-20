import Uniruledness.AbelianCover.TwoSphereSurgeryTraceLevelPieces
import Uniruledness.AbelianCover.OpenOverlapLevelHomeomorphism

/-! The upper marked level of the trace is the original open
two-sphere-surgery gluing, with its two exact piece maps. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {M : Type} [TopologicalSpace M] 

/-- The product exterior and upper cap in the trace give the
original surgery gluing at the positive marked height. -/
theorem exists_twoSphereSurgeryTrace_upperLevel_homeomorph
    {τ l u a b : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hab : a < b)
    (ht : τ ∈ Ioo l u) (ρ : M → ℝ) (hρ : ∀ x, a < ρ x)
    (e : OpenPartialHomeomorph M (twoSphereSurgeryCap b))
    (hES : e.source = ρ ⁻¹' Iio b) :
    let X := circleSurgeryTraceOutside M l u
    let Y := twoSphereSurgeryTraceHandle l u (τ + 2 * b ^ 2)
    let r := fun x : X => τ + 2 * ρ x.val.2 ^ 2
    ∀ (G : OpenPartialHomeomorph X Y),
      G.source = r ⁻¹' Iio (τ + 2 * b ^ 2) →
      (∀ x ∈ G.source, x.val.1 = τ →
        (G x).val = (positiveQuadraticMorseLevel τ hτ (e x.val.2).val).val) →
      ∀ F : OpenOverlapGlue G → ℝ,
        (∀ x, F (openOverlapGlueInl G x) = x.val.1) →
        (∀ y, F (openOverlapGlueInr G y) = quadraticMorseFunction y.val) →
        ∃ D : OpenOverlapGlue e ≃ₜ {z : OpenOverlapGlue G // F z = τ},
          (∀ x, (D (openOverlapGlueInl e x)).val =
            openOverlapGlueInl G ((circleSurgeryTraceOutsideLevel l u τ ht x).val)) ∧
          ∀ y, (D (openOverlapGlueInr e y)).val =
            openOverlapGlueInr G ((twoSphereSurgeryTraceUpperHandleLevel hτ (ha.trans hab) ht y).val) := by
  intro X Y r G hGS hEnd F hLeft hRight
  let C := twoSphereSurgeryCap b
  let W := {z : OpenOverlapGlue G // F z = τ}
  let O := circleSurgeryTraceOutsideLevel (M := M) l u τ ht
  let K := twoSphereSurgeryTraceUpperHandleLevel hτ (ha.trans hab) ht
  let i (x : M) : W := ⟨openOverlapGlueInl G (O x).val, (hLeft _).trans (O x).property⟩
  let j (y : C) : W := ⟨openOverlapGlueInr G (K y).val, (hRight _).trans (K y).property⟩
  have hi : IsOpenEmbedding i :=
    (openEmbedding_heightFiber (openOverlapGlueInl_isOpenEmbedding G) (fun x : X => x.val.1)
      F hLeft τ).comp O.isOpenEmbedding
  have hj : IsOpenEmbedding j :=
    (openEmbedding_heightFiber (openOverlapGlueInr_isOpenEmbedding G)
      (fun y : Y => quadraticMorseFunction y.val) F hRight τ).comp K.isOpenEmbedding
  have hSource (x : M) : (O x).val ∈ G.source ↔ x ∈ e.source := by
    rw [hGS, hES]
    change τ + 2 * ρ x ^ 2 < τ + 2 * b ^ 2 ↔ ρ x < b
    have hx := ha.trans (hρ x)
    have hb := ha.trans hab
    exact ⟨fun h => (sq_lt_sq₀ hx.le hb.le).mp (by linarith),
      fun h => by linarith [(sq_lt_sq₀ hx.le hb.le).mpr h]⟩
  have hGraph (x : M) (y : C) : i x = j y ↔ x ∈ e.source ∧ e x = y := by
    have h₀ : i x = j y ↔ openOverlapGlueInl G (O x).val = openOverlapGlueInr G (K y).val :=
      ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
    rw [h₀, openOverlapGlueInl_eq_inr_iff, hSource]
    refine and_congr_right fun hx => ?_
    have hX := (hSource x).mpr hx
    have hY := hEnd (O x).val hX (O x).property
    change G (O x).val = (K y).val ↔ _
    constructor
    · intro heq
      have hEq : (positiveQuadraticMorseLevel τ hτ (e x).val).val =
          (positiveQuadraticMorseLevel τ hτ y.val).val := hY.symm.trans (congrArg Subtype.val heq)
      exact Subtype.ext ((positiveQuadraticMorseLevel τ hτ).injective (Subtype.ext hEq))
    · rintro rfl
      exact Subtype.ext hY
  have hCover (z : W) : z ∈ range i ∪ range j := by
    rcases openOverlapGlue_cover G z.val with ⟨x, hx⟩ | ⟨y, hy⟩
    · have hxT : x.val.1 = τ := (hLeft x).symm.trans ((congrArg F hx).trans z.property)
      obtain ⟨w, hW⟩ := O.surjective ⟨x, hxT⟩
      exact Or.inl ⟨w, Subtype.ext ((congrArg (fun v => openOverlapGlueInl G v.val) hW).trans hx)⟩
    · have hyT : quadraticMorseFunction y.val = τ := (hRight y).symm.trans
        ((congrArg F hy).trans z.property)
      obtain ⟨w, hW⟩ := K.surjective ⟨y, hyT⟩
      exact Or.inr ⟨w, Subtype.ext ((congrArg (fun v => openOverlapGlueInr G v.val) hW).trans hy)⟩
  obtain ⟨D, hD₁, hD₂⟩ := exists_openOverlapGlue_homeomorph_of_open_cover e i j hi hj hGraph hCover
  exact ⟨D, fun x => congrArg Subtype.val (hD₁ x), fun y => congrArg Subtype.val (hD₂ y)⟩

end

end Uniruledness.AbelianCover
