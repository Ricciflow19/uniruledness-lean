import Uniruledness.AbelianCover.NormalizationCotangentLocalLogExpression

/-!
# Local residues in the polynomial branch equations
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Filter Opposite Set TopologicalSpace Uniruledness.AppendixA
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Ω := V →L[ℂ] ℂ
private abbrev Z := normalizationComplexPoints
private abbrev Y := toricComplexPoints
private abbrev c (p : Z) := (normalizationComplexPoint_has_analyticChart p).choose.chart
private abbrev f := normalizationComplexProjectionTopCat

/-- The logarithmic differential of an actual branch equation,
defined on the branch complement. -/
def toricAnalyticBranchDLog (i : MaximalChart) (b : Fin 4) (z : V) : Ω :=
  (toricAnalyticBranchCoefficient b i z)⁻¹ • fderiv ℂ (toricAnalyticBranchCoefficient b i) z

set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Replace adapted defining equations by the actual polynomial
branch equations. The nonvanishing change of equation only adds
holomorphic terms to the covector. -/
theorem toricAnalyticBranchDLog_exists_local_decomposition
    (i : MaximalChart) (a : CoverCharacter) (W : Set V) (hW : IsOpen W)
    (B : Finset (Fin 3)) (b : Fin 3 ↪ Fin 4) (L G : V → V) (m u : V → ℂ)
    (hAnalytic : ∀ z ∈ W, AnalyticAt ℂ L z ∧ AnalyticAt ℂ m z ∧ m z ≠ 0 ∧ AnalyticAt ℂ u z ∧ u z ≠ 0)
    (hG : DifferentiableOn ℂ G W)
    (hEq : ∀ j ∈ B, EqOn (fun z => L z j) (m * toricAnalyticBranchCoefficient (b j) i) W) :
    ∃ (p : V → Ω) (r : Fin 4 → V → ℂ),
      DifferentiableOn ℂ p W ∧ (∀ j, DifferentiableOn ℂ (r j) W) ∧
      (∀ j, cubicBranchWeight a j = 0 → r j = 0) ∧
      ∀ z ∈ W, (∀ j, toricAnalyticBranchCoefficient j i z ≠ 0) →
        (u z)⁻¹ • (mixedCubicBaseLogCovector B (fun j => cubicBranchWeight a (b j)) (L z) (G z)).comp
          (fderiv ℂ L z) = p z + ∑ j, r j z • toricAnalyticBranchDLog i j z := by
  classical
  let w := fun j => cubicBranchWeight a (b j)
  let A := fun j : Fin 3 => j ∈ B ∧ w j ≠ 0
  let d := fun j z => (ContinuousLinearMap.proj j : V →L[ℂ] ℂ).comp (fderiv ℂ L z)
  let s := fun j z => (u z)⁻¹ * (if j ∈ B then G z j / 3 else G z j)
  let p₀ := fun j z => if A j then (s j z / m z) • fderiv ℂ m z else s j z • d j z
  let p := fun z => ∑ j : Fin 3, p₀ j z
  let r₀ := fun j z => if A j then s j z else 0
  let r := fun k z => ∑ j : Fin 3, if b j = k then r₀ j z else 0
  have hu : DifferentiableOn ℂ (fun z => (u z)⁻¹) W := fun z hz =>
    ((hAnalytic z hz).2.2.2.1.inv (hAnalytic z hz).2.2.2.2).differentiableAt.differentiableWithinAt
  have hm : DifferentiableOn ℂ (fun z => (m z)⁻¹) W := fun z hz =>
    ((hAnalytic z hz).2.1.inv (hAnalytic z hz).2.2.1).differentiableAt.differentiableWithinAt
  have hS (j : Fin 3) : DifferentiableOn ℂ (s j) W := by
    have hJ : DifferentiableOn ℂ (fun z => G z j) W := (differentiableOn_pi.mp hG) j
    by_cases hj : j ∈ B
    · simp only [s, hj, ↓reduceIte]
      simpa only [div_eq_mul_inv] using hu.fun_mul (hJ.fun_mul (differentiableOn_const (c := (3 : ℂ)⁻¹)))
    · simp only [s, hj, ↓reduceIte]
      exact hu.fun_mul hJ
  have hp : DifferentiableOn ℂ p W := by
    unfold p
    apply DifferentiableOn.fun_sum
    intro j _
    by_cases hj : A j
    · have hDm : DifferentiableOn ℂ (fderiv ℂ m) W :=
        fun z hz => (hAnalytic z hz).2.1.fderiv.differentiableAt.differentiableWithinAt
      simp only [p₀, hj, ↓reduceIte, div_eq_mul_inv]
      exact ((hS j).fun_mul hm).fun_smul hDm
    · have hDj : DifferentiableOn ℂ (d j) W :=
        (differentiableOn_const (c := (ContinuousLinearMap.proj j : V →L[ℂ] ℂ))).clm_comp
          (fun z hz => (hAnalytic z hz).1.fderiv.differentiableAt.differentiableWithinAt)
      simp only [p₀, hj, ↓reduceIte]
      exact (hS j).fun_smul hDj
  have hr₀ (j : Fin 3) : DifferentiableOn ℂ (r₀ j) W := by
    by_cases hj : A j
    · simpa only [r₀, hj, ↓reduceIte] using hS j
    · simpa only [r₀, hj, ↓reduceIte] using differentiableOn_const (c := (0 : ℂ))
  have hr (k : Fin 4) : DifferentiableOn ℂ (r k) W := by
    apply DifferentiableOn.fun_sum
    intro j _
    by_cases h : b j = k
    · simpa only [h, ↓reduceIte] using hr₀ j
    · simpa only [h, ↓reduceIte] using differentiableOn_const (c := (0 : ℂ))
  refine ⟨p, r, hp, hr, ?_, ?_⟩
  · intro k hk
    funext z
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : b j = k
    · have h : ¬ A j := fun h => h.2 (by simpa only [w, hj] using hk)
      simp [r₀, hj, h]
    · simp [hj]
  · intro z hz hNonzero
    have hTerm (j : Fin 3) :
        ((u z)⁻¹ * mixedCubicBaseLogCoefficient B w (L z) (G z) j) • d j z =
          p₀ j z + r₀ j z • toricAnalyticBranchDLog i (b j) z := by
      by_cases hj : A j
      · have hBj := hj.1
        have hWj := hj.2
        let β := toricAnalyticBranchCoefficient (b j) i
        have hDz : d j z = β z • fderiv ℂ m z + m z • fderiv ℂ β z := by
          have he : (fun y => L y j) =ᶠ[𝓝 z] (m * β) :=
            (hW.eventually_mem hz).mono fun y hy => hEq j hBj hy
          change (ContinuousLinearMap.proj j : V →L[ℂ] ℂ).comp (fderiv ℂ L z) = _
          rw [← (ContinuousLinearMap.proj j : V →L[ℂ] ℂ).hasFDerivAt.comp z
            (hAnalytic z hz).1.differentiableAt.hasFDerivAt |>.fderiv]
          change fderiv ℂ (fun y => L y j) z = _
          rw [he.fderiv_eq, fderiv_mul (hAnalytic z hz).2.1.differentiableAt
            ((toricAnalyticBranchCoefficient_differentiable (b j) i) z), add_comm]
        have hβ : β z ≠ 0 := hNonzero (b j)
        have hMz : m z ≠ 0 := (hAnalytic z hz).2.2.1
        have hLz : L z j = m z * β z := hEq j hBj hz
        simp only [mixedCubicBaseLogCoefficient, hBj, hWj, ↓reduceIte, hLz, hDz,
          p₀, r₀, hj, toricAnalyticBranchDLog, s, smul_add, smul_smul]
        have hCancel₁ : ((u z)⁻¹ * (G z j / (3 * (m z * β z)))) * β z =
            ((u z)⁻¹ * (G z j / 3)) / m z := by field_simp [hβ, hMz]
        have hCancel₂ : ((u z)⁻¹ * (G z j / (3 * (m z * β z)))) * m z =
            ((u z)⁻¹ * (G z j / 3)) * (β z)⁻¹ := by field_simp [hβ, hMz]
        rw [hCancel₁, hCancel₂]
      · have h : ¬ (j ∈ B ∧ w j ≠ 0) := hj
        by_cases hBj : j ∈ B
        · have hWj : w j = 0 := by by_contra hh; exact h ⟨hBj, hh⟩
          simp [mixedCubicBaseLogCoefficient, s, p₀, r₀, hj, hBj, hWj]
          exact zero_smul ℂ (toricAnalyticBranchDLog i (b j) z)
        · simp [mixedCubicBaseLogCoefficient, s, p₀, r₀, hj, hBj]
          exact zero_smul ℂ (toricAnalyticBranchDLog i (b j) z)
    have hR : (∑ k, r k z • toricAnalyticBranchDLog i k z) =
        ∑ j : Fin 3, r₀ j z • toricAnalyticBranchDLog i (b j) z := by
      have hExpand (k : Fin 4) : r k z • toricAnalyticBranchDLog i k z =
          ∑ j : Fin 3, (if b j = k then r₀ j z else (0 : ℂ)) • toricAnalyticBranchDLog i k z := by
        apply ContinuousLinearMap.ext
        intro v
        simp only [r, smul_apply, sum_apply, smul_eq_mul, Finset.sum_mul]
      simp_rw [hExpand]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single (b j)]
      · simp
      · intro k _ hk
        rw [ite_eq_right (Ne.symm hk)]
        exact zero_smul ℂ (toricAnalyticBranchDLog i k z)
      · simp
    rw [hR, ← Finset.sum_add_distrib]
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply, mixedCubicBaseLogCovector_apply, sum_apply,
      smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simpa only [d, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, mul_assoc] using congrArg (fun E : Ω => E v) (hTerm j)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual unramified cotangent quotient has local expressions
with holomorphic residue coefficients along its nontrivial branches. -/
theorem normalizationAnalyticCotangentCharacter_exists_local_branchResidues
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter) (U : Opens Y)
    (ω : holomorphicCotangentSections c (f.frameHom U))
    (hEigen : ∀ g : CoverCharacter,
      (normalizationAnalyticCotangentCharacterDeck (complexCubeRootParameterOfPrimitive hξ) g).app
        (op U) ω = cubicDeckWeight ξ a g • ω)
    (i : MaximalChart) (η : V → Ω)
    (hη : ∀ (A : NormalizationComplexAnalyticChart),
      (∀ q ∈ A.chart.source, normalizationProjectionInVertex i q = A.chart q) →
      ∀ (z : V), toricComplexVertexMap i z ∈ (U : Set Y) ∩ toricComplexBranchComplement →
      z ∈ A.chart.target →
      ∀ hP : normalizationComplexProjection (A.chart.symm z) = toricComplexVertexMap i z,
      η z = (normalizationVertexCharacterFrameValue i z (A.chart.symm z) hP a)⁻¹ •
        normalizationAnalyticCotangentChartCoordinates A (f.frameHom U) ω z)
    (z₀ : V) (hz₀ : toricComplexVertexMap i z₀ ∈ U) :
    ∃ (W : Set V) (p : V → Ω) (r : Fin 4 → V → ℂ),
      IsOpen W ∧ z₀ ∈ W ∧ MapsTo (toricComplexVertexMap i) W U ∧
      DifferentiableOn ℂ p W ∧ (∀ j, DifferentiableOn ℂ (r j) W) ∧
      (∀ j, cubicBranchWeight a j = 0 → r j = 0) ∧
      ∀ z ∈ W, toricComplexVertexMap i z ∈ toricComplexBranchComplement →
        η z = p z + ∑ j, r j z • toricAnalyticBranchDLog i j z := by
  obtain ⟨W, B, b, L, G, m, u, hW, hzW, hMap, hAnalytic, hG, hEq, hL⟩ :=
    normalizationAnalyticCotangentCharacter_exists_local_logExpression hξ a U ω hEigen i η hη z₀ hz₀
  obtain ⟨p, r, hp, hr, hZero, hR⟩ := toricAnalyticBranchDLog_exists_local_decomposition
    i a W hW B b L G m u hAnalytic hG hEq
  refine ⟨W, p, r, hW, hzW, hMap, hp, hr, hZero, fun z hz hUnram => ?_⟩
  exact (hL z hz hUnram).trans (hR z hz
    ((toricComplexBranchComplement_chart i _ (toricComplexVertexMap_schemePoint i) z).mp hUnram))

end

end Uniruledness.AbelianCover
