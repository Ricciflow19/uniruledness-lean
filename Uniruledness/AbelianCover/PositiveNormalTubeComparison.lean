import Uniruledness.AbelianCover.TubularIsotopyComparison
import Uniruledness.AbelianCover.PositiveVerticalInterpolation
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! Compare a tubular chart with one whose vertical frame is positively normalized. -/

namespace Uniruledness.AbelianCover

open Filter Function Matrix Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {J E V G M : Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold 𝓘(ℝ, G) ∞ M] [T2Space M] [CompactSpace M]
  {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]

private abbrev Sphere (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1
private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev TubeModel (m : ℕ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  (𝓡 m).prod (Model V)
private abbrev Tube (E V : Type*) [NormedAddCommGroup E] := Sphere E × V

set_option maxHeartbeats 6100000 in
set_option backward.isDefEq.respectTransparency false in
/-- If the derivative of a second tube, written through the first,
acts on the vertical quotient by a positive definite matrix, the
two tubes are carried to one another on a smaller disk by an ambient
diffeomorphism. The horizontal correction to the frame is unrestricted. -/
theorem exists_ambientDiffeomorph_align_positiveNormalDerivative
    (T₀ T₁ : OpenPartialHomeomorph (Tube E V) M)
    (hT₀ : ContMDiffOn (TubeModel m V) (Model G) ∞ T₀ T₀.source)
    (hTi₀ : ContMDiffOn (Model G) (TubeModel m V) ∞ T₀.symm T₀.target)
    (hT₁ : ContMDiffOn (TubeModel m V) (Model G) ∞ T₁ T₁.source)
    (hTi₁ : ContMDiffOn (Model G) (TubeModel m V) ∞ T₁.symm T₁.target)
    (hS₀ : ∀ p : Sphere E, (p, 0) ∈ T₀.source)
    (hS₁ : ∀ p : Sphere E, (p, 0) ∈ T₁.source)
    (hZero : ∀ p : Sphere E, T₀ (p, 0) = T₁ (p, 0))
    (p₀ : Sphere E) (b : (J → ℝ) ≃L[ℝ] V)
    (P : Sphere E → Matrix J J ℝ) (hP : ∀ p, (P p).PosDef)
    (hVertical : ∀ (p : Sphere E) (u : Euc m) (v : V), ∃ u' : Euc m,
      (mfderiv (TubeModel m V) (Model G) T₁ (p, 0) : (Euc m × V) →L[ℝ] G) (u, v) =
      (mfderiv (TubeModel m V) (Model G) T₀ (p, 0) : (Euc m × V) →L[ℝ] G) (u', b (P p *ᵥ b.symm v))) :
    ∃ r > 0, ∃ D : M ≃ₘ^∞⟮Model G, Model G⟯ M,
      ∀ (p : Sphere E) (v : V), ‖v‖ ≤ r → D (T₁ (p, v)) = T₀ (p, v) := by
  apply exists_ambientDiffeomorph_align_tubularCharts T₀ T₁ hT₀ hT₁ hTi₁ hS₀ hS₁ hZero p₀
  intro p s hs
  let q : Tube E V := (p, 0)
  let T := T₀.trans T₁.symm
  have hT₁q : T₀ q ∈ T₁.target := by
    change T₀ (p, 0) ∈ T₁.target
    rw [hZero]
    exact T₁.map_source (hS₁ p)
  have hq : q ∈ T.source := ⟨hS₀ p, hT₁q⟩
  have hTq : T q = q := by
    change T₁.symm (T₀ (p, 0)) = (p, 0)
    rw [hZero, T₁.left_inv (hS₁ p)]
  have hT : ContMDiffOn (TubeModel m V) (TubeModel m V) ∞ T T.source :=
    hTi₁.comp (hT₀.mono inter_subset_left) (fun _ hz => hz.2)
  have hdT := (hT.contMDiffAt (T.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have hEq : T₁ ∘ T =ᶠ[𝓝 q] T₀ := (T.open_source.eventually_mem hq).mono fun z hz =>
    T₁.right_inv hz.2
  let A₀ : (Euc m × V) →L[ℝ] G := mfderiv (TubeModel m V) (Model G) T₀ q
  let A₁ : (Euc m × V) →L[ℝ] G := mfderiv (TubeModel m V) (Model G) T₁ q
  let D : (Euc m × V) →L[ℝ] (Euc m × V) := mfderiv (TubeModel m V) (TubeModel m V) T q
  have hC : A₁.comp D = A₀ := by
    have hT₁At : MDifferentiableAt (TubeModel m V) (Model G) T₁ (T q) := by
      rw [hTq]
      exact (hT₁.contMDiffAt (T₁.open_source.mem_nhds (hS₁ p))).mdifferentiableAt (by simp)
    have h := mfderiv_comp q hT₁At hdT
    rw [hEq.mfderiv_eq] at h
    change A₀ = (mfderiv (TubeModel m V) (Model G) T₁ (T q) : (Euc m × V) →L[ℝ] G).comp D at h
    rw [hTq] at h
    exact h.symm
  have hA₀ : Injective A₀ := by
    let d : PartialDiffeomorph (TubeModel m V) (Model G) (Tube E V) M ∞ :=
      { toPartialEquiv := T₀.toPartialEquiv, open_source := T₀.open_source, open_target := T₀.open_target
        contMDiffOn_toFun := hT₀, contMDiffOn_invFun := hTi₀ }
    obtain ⟨A, hA⟩ := (d.isLocalDiffeomorphAt _ _ _ (hS₀ p)).isInvertible_mfderiv (by simp)
    let L : (Euc m × V) ≃L[ℝ] G := A
    have hL : (L : (Euc m × V) →L[ℝ] G) = A₀ := hA
    rw [← hL]
    exact L.injective
  let L := tubularTransitionVerticalDerivative (T₁.symm ∘ T₀) p
  have hL (v : V) : L v = (D (0, v)).2 := by
    have h := zeroSection_verticalDerivative_eq T p hdT v
    rw [mfderiv_eq_fderiv] at h
    change L v = (D (0, v)).2 at h
    exact h
  have hDet := (Matrix.isUnit_iff_isUnit_det (P p)).mp (hP p).isUnit
  have hAns (v : V) : L v = b ((P p)⁻¹ *ᵥ b.symm v) := by
    let w := D (0, v)
    obtain ⟨u, hu⟩ := hVertical p w.1 w.2
    have hA := congrArg (fun L : (Euc m × V) →L[ℝ] G => L (0, v)) hC
    change A₁ w = A₀ (0, v) at hA
    change A₁ (w.1, w.2) = A₀ (u, b (P p *ᵥ b.symm w.2)) at hu
    have hv := congrArg (Prod.snd : Euc m × V → V) (hA₀ (hu.symm.trans hA))
    change b (P p *ᵥ b.symm w.2) = v at hv
    have hVec : P p *ᵥ b.symm w.2 = b.symm v := by rw [← hv, b.symm_apply_apply]
    rw [hL, ← hVec, mulVec_mulVec, Matrix.nonsing_inv_mul _ hDet, one_mulVec, b.apply_symm_apply]
  exact injective_interpolatedVertical_of_posDef b (P p)⁻¹ (hP p).inv L hAns hs

end

end Uniruledness.AbelianCover
