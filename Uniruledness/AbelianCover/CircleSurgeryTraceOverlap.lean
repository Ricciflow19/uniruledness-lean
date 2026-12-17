import Uniruledness.AbelianCover.CircleSurgeryWithPrescribedCutoff
import Uniruledness.AbelianCover.MorseTraceCapTransition

/-! A prescribed circle-surgery annulus extends over the regular
collar of the quadratic surgery trace. -/

namespace Uniruledness.AbelianCover

open Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev Sphere (n : ℕ) := sphere (0 : Euc (n + 1)) 1

variable {M : Type} [TopologicalSpace M] {n : ℕ} [ChartedSpace (Euc (n + 2)) M]

local instance traceCircleCoreDimension : Fact (finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩
local instance traceCircleNormalDimension (n : ℕ) : Fact (finrank ℝ (Euc (n + 1)) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

set_option maxHeartbeats 13900000 in
/-- Extend the prescribed annulus into the trace. The product height
and radial cutoff become the exact quadratic height and squared
radius of the handle. -/
theorem exists_circleSurgeryTrace_ambient_overlap
    (q : Sphere n) {τ l u a b : ℝ}
    (hτ : 0 < τ) (hlu : l < u) (ha : 0 < a) (hab : a < b) (hl : -(τ + 2 * a ^ 2) ≤ l) (hu : u ≤ τ + 2 * a ^ 2)
    (ρ : M → ℝ)
    (e : OpenPartialHomeomorph M (circleSurgeryCap n b))
    (hES : e.source = ρ ⁻¹' Iio b) (hET : e.target = {y | a < ‖y.val.1‖})
    (hRadial : ∀ x ∈ e.source, ρ x = ‖(e x).val.1‖) :
    letI := circleSurgeryCapEuclideanChartedSpace n b
    ∀ (_he : ContMDiffOn (J (Euc (n + 2))) (J (Euc (n + 2))) ∞ e e.source)
      (_hei : ContMDiffOn (J (Euc (n + 2))) (J (Euc (n + 2))) ∞ e.symm e.target),
      ∃ D : PartialDiffeomorph ((J ℝ).prod (J (Euc (n + 2)))) (J (ℂ × Euc (n + 1)))
        (ℝ × M) (ℂ × Euc (n + 1)) ∞,
        D.source = Ioo l u ×ˢ (ρ ⁻¹' Iio b) ∧
        D.target = morseTraceAngularRegion (E := ℂ) (V := Euc (n + 1)) l u
          (τ + 2 * a ^ 2) (τ + 2 * b ^ 2) ∧
        ∀ x ∈ D.source, quadraticMorseFunction (D x) = x.1 ∧
          quadraticMorseSquaredRadius (D x) = τ + 2 * ρ x.2 ^ 2 ∧
          (x.1 = τ → D x = (positiveQuadraticMorseLevel τ hτ (e x.2).val).val) ∧
          (x.1 = -τ → D x = (negativeQuadraticMorseLevel τ hτ
            (((logarithmicPolarHomeomorph (1 : Circle)).symm (e x.2).val.1).2,
              ‖(e x.2).val.1‖ • (e x.2).val.2.val)).val) := by
  let K := circleSurgeryCap n b
  let : ChartedSpace (ℂ × Euc n) K := inferInstanceAs (ChartedSpace (ModelProd ℂ (Euc n)) K)
  let := circleSurgeryCapEuclideanChartedSpace n b
  let := circleSurgeryCap_isManifold n b
  intro he hei
  have hN : IsManifold ((J ℂ).prod (𝓡 n)) ∞ K := by infer_instance
  let : IsManifold (J (ℂ × Euc n)) ∞ K := by
    rw [show J (ℂ × Euc n) = (J ℂ).prod (𝓡 n) from modelWithCornersSelf_prod]
    exact hN
  let F := diffeomorphToRealLinearChartedSpace (M := K) (n := ∞) (circleSurgeryCapModelCoordinates n)
  have hE : ContMDiffOn (J (Euc (n + 2))) ((J ℂ).prod (𝓡 n)) ∞ e e.source := by
    rw [← show J (ℂ × Euc n) = (J ℂ).prod (𝓡 n) from modelWithCornersSelf_prod]
    exact F.symm.contMDiff.comp_contMDiffOn he
  have hEi : ContMDiffOn ((J ℂ).prod (𝓡 n)) (J (Euc (n + 2))) ∞ e.symm e.target := by
    rw [← show J (ℂ × Euc n) = (J ℂ).prod (𝓡 n) from modelWithCornersSelf_prod]
    exact hei.comp F.contMDiff.contMDiffOn (fun _ h => h)
  let e₀ : PartialDiffeomorph (J (Euc (n + 2))) ((J ℂ).prod (𝓡 n)) M K ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := hE
      contMDiffOn_invFun := hEi }
  let k₀ : K := ⟨(0, q), by
    change ‖(0 : ℂ)‖ < b
    simpa using ha.trans hab⟩
  let j := opensInclusion_partialDiffeomorph (I := (J ℂ).prod (𝓡 n)) K ⟨k₀⟩
  let e₁ := e₀.trans j
  have hjT : j.target = (K : Set (ℂ × Sphere n)) := Opens.openPartialHomeomorphSubtypeCoe_target K ⟨k₀⟩
  have he₁S : e₁.source = e.source := by
    ext x
    change (x ∈ e.source ∧ e₀ x ∈ (univ : Set K)) ↔ x ∈ e.source
    simp
  have he₁T : e₁.target = {y : ℂ × Sphere n | ‖y.1‖ ∈ Ioo a b} := by
    ext y
    change (y ∈ j.target ∧ j.symm y ∈ e.target) ↔ _
    constructor
    · rintro ⟨hy, hyE⟩
      have hB' : y ∈ (K : Set (ℂ × Sphere n)) := hjT ▸ hy
      have hB : ‖y.1‖ < b := hB'
      have hA' : j.symm y ∈ {y : K | a < ‖y.val.1‖} := hET ▸ hyE
      have hA : a < ‖(j.symm y).val.1‖ := hA'
      have hEq : (j.symm y).val = y := j.right_inv hy
      exact ⟨hEq ▸ hA, hB⟩
    · intro h
      have hy : y ∈ j.target := hjT.symm ▸ h.2
      have hEq : (j.symm y).val = y := j.right_inv hy
      exact ⟨hy, hET.symm ▸ (show a < ‖(j.symm y).val.1‖ from hEq.symm ▸ h.1)⟩
  let P := PartialDiffeomorph.prodMap (Diffeomorph.refl (J ℝ) ℝ ∞).toPartialDiffeomorph e₁
  obtain ⟨Q, hQS, hQT, hQ⟩ := exists_morseTraceCapTransition (m := 1) (n := n)
    (1 : Circle) q hτ hlu ha hab hl hu
  let D := P.trans Q
  have hPS : P.source = univ ×ˢ e.source := by
    change univ ×ˢ e₁.source = _
    rw [he₁S]
  have hPT : P.target = univ ×ˢ {y : ℂ × Sphere n | ‖y.1‖ ∈ Ioo a b} := by
    change univ ×ˢ e₁.target = _
    rw [he₁T]
  have hp (x : ℝ × M) : P x = (x.1, (e x.2).val) := rfl
  have hDS : D.source = Ioo l u ×ˢ (ρ ⁻¹' Iio b) := by
    ext x
    change (x ∈ P.source ∧ P x ∈ Q.source) ↔ _
    rw [hPS, hQS, hp]
    constructor
    · rintro ⟨hx, hH, _⟩
      exact ⟨hH, hES ▸ hx.2⟩
    · intro hx
      have heX : x.2 ∈ e.source := hES.symm ▸ hx.2
      have hA' : e x.2 ∈ {y : K | a < ‖y.val.1‖} := hET ▸ e.map_source heX
      have hA : a < ‖(e x.2).val.1‖ := hA'
      have hB : ‖(e x.2).val.1‖ < b := (e x.2).property
      exact ⟨⟨mem_univ _, heX⟩, hx.1, hA, hB⟩
  have hDT : D.target = Q.target := by
    ext y
    change (y ∈ Q.target ∧ Q.symm y ∈ P.target) ↔ y ∈ Q.target
    refine ⟨And.left, fun hy => ⟨hy, ?_⟩⟩
    have hSrc : Q.symm y ∈ Q.source := Q.map_target hy
    rw [hQS] at hSrc
    rw [hPT]
    exact ⟨mem_univ _, hSrc.2⟩
  refine ⟨D, hDS, hDT.trans hQT, ?_⟩
  intro x hx
  have hP : x ∈ P.source := hx.1
  have hSrc : x.2 ∈ e.source := (hPS ▸ hP).2
  have hEq := hQ (P x) hx.2
  rw [hp] at hEq
  have hQx : D x = Q (x.1, (e x.2).val) := congrArg (fun z => Q z) (hp x)
  rw [hQx]
  exact ⟨hEq.1, hEq.2.1.trans (congrArg (fun r => τ + 2 * r ^ 2) (hRadial x.2 hSrc).symm),
    hEq.2.2⟩

end

end Uniruledness.AbelianCover
