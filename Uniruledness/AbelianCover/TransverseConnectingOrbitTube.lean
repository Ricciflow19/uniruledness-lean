import Uniruledness.AbelianCover.ComplementaryIntersectionProductChart
import Uniruledness.AbelianCover.RegularOrbitTubeChart

/-! At a transverse meeting of the transported spheres, their
flow saturations are simultaneous coordinate planes along
the regular segment of the connecting orbit. -/

namespace Uniruledness.AbelianCover

open Function Module Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D D' F E P Q N M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [NormedSpace ℝ D'] [FiniteDimensional ℝ D']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace P] [ChartedSpace D P] [TopologicalSpace Q] [ChartedSpace D' Q]
  [TopologicalSpace N] [ChartedSpace F N] [TopologicalSpace M] [ChartedSpace E M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ

set_option maxHeartbeats 3900000 in
/-- In a tube through a transverse intersection in the
reference level, both flow-saturated sheets are exact
coordinate planes, and the last coordinate is height. -/
theorem exists_transverse_connecting_orbit_tube
    (f : M → ℝ) (i : N → M)
    (Φ : M × ℝ → M) (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    (C : OpenPartialHomeomorph (N × ℝ) M)
    (hC : ContMDiffOn ((Model F).prod R) (Model E) ∞ C C.source)
    (hCi : ContMDiffOn (Model E) ((Model F).prod R) ∞ C.symm C.target)
    {l u b : ℝ} (hCS : C.source = (univ : Set N) ×ˢ Ioo l u)
    (hHeight : ∀ z ∈ C.source, f (C z) = z.2)
    (hBase : ∀ x, C (x, b) = i x)
    (τ : N × ℝ → ℝ) (hFlowChart : ∀ z ∈ C.source, C z = Φ (i z.1, τ z))
    (e : P → N) (j : Q → N)
    (he : ContMDiff (Model D) (Model F) ∞ e) (hj : ContMDiff (Model D') (Model F) ∞ j)
    (heEmb : IsClosedEmbedding e) (hjEmb : IsClosedEmbedding j)
    (hDim : finrank ℝ D + finrank ℝ D' = finrank ℝ F)
    {x : P} {y : Q} (hMeet : e x = j y)
    (hTrans : IsTransverseIntersectionAt (D := D) (D' := D') (F := F) e j x y) :
    ∃ (a : D) (d : D') (A : Set (D × D')) (T : OpenPartialHomeomorph ((D × D') × ℝ) M)
      (σ : (D × D') × ℝ → ℝ),
      IsOpen A ∧ (a, d) ∈ A ∧ T.source = A ×ˢ Ioo l u ∧
      ContMDiffOn ((Model (D × D')).prod R) (Model E) ∞ T T.source ∧
      ContMDiffOn (Model E) ((Model (D × D')).prod R) ∞ T.symm T.target ∧
      T ((a, d), b) = i (e x) ∧
      (∀ z ∈ T.source, f (T z) = z.2 ∧
        (T z ∈ C '' (range e ×ˢ Ioo l u) ↔ z.1.2 = d) ∧
        (T z ∈ C '' (range j ×ˢ Ioo l u) ↔ z.1.1 = a)) ∧
      ∀ z ∈ A, ∀ s t, s ∈ Ioo l u → t ∈ Ioo l u →
        Φ (T (z, s), σ (z, t) - σ (z, s)) = T (z, t) := by
  obtain ⟨a, d, B, h₀, hB₀, hB, hBi, hAxes⟩ :=
    exists_complementary_closedIntersection_product_chart e j he hj heEmb hjEmb hDim hMeet hTrans
  obtain ⟨T, hTS, hT, hTi, hTEq, hTHeight, hTB, hTFlow⟩ :=
    exists_regular_orbit_tube_chart f i Φ hAdd C hC hCi hCS hHeight hBase τ hFlowChart B hB hBi
  refine ⟨a, d, B.source, T, fun z => τ (B z.1, z.2), B.open_source, h₀, hTS,
    hT, hTi, (hTB _).trans (congrArg i hB₀), ?_, hTFlow⟩
  intro z hz
  have hz' : z ∈ B.source ×ˢ Ioo l u := hTS ▸ hz
  have hxC : (B z.1, z.2) ∈ C.source := hCS.symm ▸ ⟨mem_univ _, hz'.2⟩
  have hCylinder (S : Set N) : T z ∈ C '' (S ×ˢ Ioo l u) ↔ B z.1 ∈ S := by
    rw [hTEq]
    constructor
    · rintro ⟨w, hw, heq⟩
      have hwC : w ∈ C.source := hCS.symm ▸ ⟨mem_univ _, hw.2⟩
      have hFirst : w.1 = B z.1 := congrArg Prod.fst (C.injOn hwC hxC heq)
      exact hFirst ▸ hw.1
    · intro h
      exact ⟨(B z.1, z.2), ⟨h, hz'.2⟩, rfl⟩
  have hAxis := hAxes z.1 hz'.1
  exact ⟨hTHeight z hz, (hCylinder _).trans hAxis.1, (hCylinder _).trans hAxis.2⟩

end

end Uniruledness.AbelianCover
