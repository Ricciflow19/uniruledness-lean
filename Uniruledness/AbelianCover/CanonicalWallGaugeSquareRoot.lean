import Mathlib.Tactic.FieldSimp
import Uniruledness.AbelianCover.CanonicalWallOddTransition
import Uniruledness.AbelianCover.ContinuousComplexSquareRoot

/-!
# The canonical wall obstruction under changes of continuous frames
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [SimplyConnectedSpace A] [SimplyConnectedSpace B] [LocallyPathConnectedSpace A] [LocallyPathConnectedSpace B]

/-- An obstruction to a periodic square root survives multiplication
by nonvanishing gauges defined on simply connected neighborhoods. -/
theorem no_periodicSquareRoot_mul_gauges
    (f : C(A, ℂ)) (g : C(B, ℂ)) (hf : ∀ a, f a ≠ 0) (hg : ∀ b, g b ≠ 0)
    (a : ℝ → A) (b : ℝ → B) (ha : Continuous a) (hb : Continuous b)
    (hpa : Function.Periodic a 1) (hpb : Function.Periodic b 1) (u : ℝ → ℂ)
    (hu : ¬ ∃ r : ℝ → ℂ, Continuous r ∧ Function.Periodic r 1 ∧ ∀ t, r t ^ 2 = u t) :
    ¬ ∃ r : ℝ → ℂ, Continuous r ∧ Function.Periodic r 1 ∧
      ∀ t, r t ^ 2 = f (a t) * g (b t) * u t := by
  rintro ⟨r, hr, hp, hs⟩
  obtain ⟨F, hF⟩ := exists_continuousComplexSquareRoot f hf
  obtain ⟨G, hG⟩ := exists_continuousComplexSquareRoot g hg
  have hNF (x : A) : F x ≠ 0 := by
    intro he
    exact hf x ((hF x).symm.trans (by rw [he, zero_pow (by decide : 2 ≠ 0)]))
  have hNG (x : B) : G x ≠ 0 := by
    intro he
    exact hg x ((hG x).symm.trans (by rw [he, zero_pow (by decide : 2 ≠ 0)]))
  apply hu
  refine ⟨fun t => r t / (F (a t) * G (b t)), ?_, ?_, ?_⟩
  · exact hr.div ((F.continuous.comp ha).mul (G.continuous.comp hb))
      (fun t => mul_ne_zero (hNF (a t)) (hNG (b t)))
  · intro t
    change r (t + 1) / (F (a (t + 1)) * G (b (t + 1))) = r t / (F (a t) * G (b t))
    rw [hp t, hpa t, hpb t]
  · intro t
    change (r t / (F (a t) * G (b t))) ^ 2 = u t
    rw [div_pow, mul_pow, hs t, hF, hG]
    field_simp [hf (a t), hg (b t)] <;> ring

local instance canonicalGaugeBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ

set_option maxRecDepth 3072 in
set_option maxHeartbeats 10500000 in
set_option backward.isDefEq.respectTransparency false in
/-- For the actual lifted canonical cube, the odd-wall obstruction
survives all continuous frame changes extending over the two simply
connected chart neighborhoods. -/
theorem hBranchComplexKummer_canonicalCube_no_periodicSquareRoot_after_gauges
    (f : C(A, ℂ)) (g : C(B, ℂ)) (hf : ∀ a, f a ≠ 0) (hg : ∀ b, g b ≠ 0)
    (a : ℝ → A) (b : ℝ → B) (ha : Continuous a) (hb : Continuous b)
    (hpa : Function.Periodic a 1) (hpb : Function.Periodic b 1) :
    letI := hBranchToricFunctionField_charZero ℂ
    let Z := toricKummerCover ℂ (hBranchRatio ℂ)
    let p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
    let M := schemeCanonicalCube ℂ (p ≫ toricStructureMap ℂ) 3
    ∃ c : CoverCharacter → (wallCurve ℂ 0 ⟶ Z),
      (∀ j, IsClosedImmersion (c j)) ∧ (∀ j, c j ≫ p = wallCurveInclusion ℂ 0) ∧
      ∀ j (E : WallAffineFrames ℂ ((Scheme.Modules.pullback (c j)).obj M)),
        ¬ ∃ r : ℝ → ℂ, Continuous r ∧ Function.Periodic r 1 ∧
          ∀ t, r t ^ 2 = f (a t) * g (b t) * complexLaurentOnCircle
            (specStructureModuleIsoUnit
              ((wallFrameOnLaurent ℂ 1 (E 1)).symm ≪≫ wallFrameOnLaurent ℂ 0 (E 0))) t := by
  letI := hBranchToricFunctionField_charZero ℂ
  obtain ⟨c, hC, hP, hOdd⟩ := hBranchComplexKummer_canonicalCube_no_periodicSquareRoot
  exact ⟨c, hC, hP, fun j E => no_periodicSquareRoot_mul_gauges f g hf hg a b ha hb hpa hpb _ (hOdd j E)⟩

end

end Uniruledness.AbelianCover
