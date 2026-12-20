import Uniruledness.AbelianCover.TwoSphereSurgeryWithPrescribedCutoff
import Uniruledness.AbelianCover.MorseTraceCapTransition

/-! A prescribed two-sphere-surgery annulus extends over the regular
collar of the quadratic surgery trace. -/

namespace Uniruledness.AbelianCover

open Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev Core := sphere (0 : Euc 3) 1
private abbrev Belt := sphere (0 : Euc 4) 1

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Euc 6) M]

local instance traceTwoSphereCoreDimension : Fact (finrank ℝ (Euc 3) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩
local instance traceTwoSphereBeltDimension : Fact (finrank ℝ (Euc 4) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

set_option maxHeartbeats 13900000 in
/-- Extend the prescribed annulus into the trace. The product height
and radial cutoff become the exact quadratic height and squared
radius of the handle. -/
theorem exists_twoSphereSurgeryTrace_ambient_overlap
    (p₀ : Core) (q : Belt) {τ l u a b : ℝ}
    (hτ : 0 < τ) (hlu : l < u) (ha : 0 < a) (hab : a < b) (hl : -(τ + 2 * a ^ 2) ≤ l) (hu : u ≤ τ + 2 * a ^ 2)
    (ρ : M → ℝ)
    (e : OpenPartialHomeomorph M (twoSphereSurgeryCap b))
    (hES : e.source = ρ ⁻¹' Iio b) (hET : e.target = {y | a < ‖y.val.1‖})
    (hRadial : ∀ x ∈ e.source, ρ x = ‖(e x).val.1‖) :
    letI := twoSphereSurgeryCapEuclideanChartedSpace b
    ∀ (_he : ContMDiffOn (J (Euc 6)) (J (Euc 6)) ∞ e e.source)
      (_hei : ContMDiffOn (J (Euc 6)) (J (Euc 6)) ∞ e.symm e.target),
      ∃ D : PartialDiffeomorph ((J ℝ).prod (J (Euc 6))) (J (Euc 3 × Euc 4))
        (ℝ × M) (Euc 3 × Euc 4) ∞,
        D.source = Ioo l u ×ˢ (ρ ⁻¹' Iio b) ∧
        D.target = morseTraceAngularRegion (E := Euc 3) (V := Euc 4) l u
          (τ + 2 * a ^ 2) (τ + 2 * b ^ 2) ∧
        ∀ x ∈ D.source, quadraticMorseFunction (D x) = x.1 ∧
          quadraticMorseSquaredRadius (D x) = τ + 2 * ρ x.2 ^ 2 ∧
          (x.1 = τ → D x = (positiveQuadraticMorseLevel τ hτ (e x.2).val).val) ∧
          (x.1 = -τ → D x = (negativeQuadraticMorseLevel τ hτ
            (((logarithmicPolarHomeomorph p₀).symm (e x.2).val.1).2,
              ‖(e x.2).val.1‖ • (e x.2).val.2.val)).val) := by
  let K := twoSphereSurgeryCap b
  let : ChartedSpace (Euc 3 × Euc 3) K := inferInstanceAs (ChartedSpace (ModelProd (Euc 3) (Euc 3)) K)
  let := twoSphereSurgeryCapEuclideanChartedSpace b
  let := twoSphereSurgeryCap_isManifold b
  intro he hei
  have hN : IsManifold ((J (Euc 3)).prod (𝓡 3)) ∞ K := by infer_instance
  let : IsManifold (J (Euc 3 × Euc 3)) ∞ K := by
    rw [show J (Euc 3 × Euc 3) = (J (Euc 3)).prod (𝓡 3) from modelWithCornersSelf_prod]
    exact hN
  let F := diffeomorphToRealLinearChartedSpace (M := K) (n := ∞) (twoSphereSurgeryCapModelCoordinates)
  have hE : ContMDiffOn (J (Euc 6)) ((J (Euc 3)).prod (𝓡 3)) ∞ e e.source := by
    rw [← show J (Euc 3 × Euc 3) = (J (Euc 3)).prod (𝓡 3) from modelWithCornersSelf_prod]
    exact F.symm.contMDiff.comp_contMDiffOn he
  have hEi : ContMDiffOn ((J (Euc 3)).prod (𝓡 3)) (J (Euc 6)) ∞ e.symm e.target := by
    rw [← show J (Euc 3 × Euc 3) = (J (Euc 3)).prod (𝓡 3) from modelWithCornersSelf_prod]
    exact hei.comp F.contMDiff.contMDiffOn (fun _ h => h)
  let e₀ : PartialDiffeomorph (J (Euc 6)) ((J (Euc 3)).prod (𝓡 3)) M K ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := hE
      contMDiffOn_invFun := hEi }
  let k₀ : K := ⟨(0, q), by
    change ‖(0 : Euc 3)‖ < b
    simpa using ha.trans hab⟩
  let j := opensInclusion_partialDiffeomorph (I := (J (Euc 3)).prod (𝓡 3)) K ⟨k₀⟩
  let e₁ := e₀.trans j
  have hjT : j.target = (K : Set (Euc 3 × Belt)) := Opens.openPartialHomeomorphSubtypeCoe_target K ⟨k₀⟩
  have he₁S : e₁.source = e.source := by
    ext x
    change (x ∈ e.source ∧ e₀ x ∈ (univ : Set K)) ↔ x ∈ e.source
    simp
  have he₁T : e₁.target = {y : Euc 3 × Belt | ‖y.1‖ ∈ Ioo a b} := by
    ext y
    change (y ∈ j.target ∧ j.symm y ∈ e.target) ↔ _
    constructor
    · rintro ⟨hy, hyE⟩
      have hB' : y ∈ (K : Set (Euc 3 × Belt)) := hjT ▸ hy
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
  obtain ⟨Q, hQS, hQT, hQ⟩ := exists_morseTraceCapTransition (m := 2) (n := 3)
    p₀ q hτ hlu ha hab hl hu
  let D := P.trans Q
  have hPS : P.source = univ ×ˢ e.source := by
    change univ ×ˢ e₁.source = _
    rw [he₁S]
  have hPT : P.target = univ ×ˢ {y : Euc 3 × Belt | ‖y.1‖ ∈ Ioo a b} := by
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
