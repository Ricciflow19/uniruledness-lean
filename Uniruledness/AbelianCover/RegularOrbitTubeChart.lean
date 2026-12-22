import Uniruledness.AbelianCover.RegularBandOrbitProduct

/-! A chart inside the reference level of a regular orbit
product extends to a tubular chart along those orbits. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D F E N M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace N] [ChartedSpace F N]
  [TopologicalSpace M] [ChartedSpace E M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ

set_option maxHeartbeats 2700000 in
/-- The regular level chart extends along a flow to an open
tube chart. Its last coordinate is height, and the lines
with fixed transverse coordinates follow the same orbits. -/
theorem exists_regular_orbit_tube_chart
    (f : M → ℝ) (i : N → M)
    (Φ : M × ℝ → M) (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    (C : OpenPartialHomeomorph (N × ℝ) M)
    (hC : ContMDiffOn ((Model F).prod R) (Model E) ∞ C C.source)
    (hCi : ContMDiffOn (Model E) ((Model F).prod R) ∞ C.symm C.target)
    {l u b : ℝ} (hCS : C.source = (univ : Set N) ×ˢ Ioo l u)
    (hHeight : ∀ z ∈ C.source, f (C z) = z.2)
    (hBase : ∀ x, C (x, b) = i x)
    (τ : N × ℝ → ℝ) (hFlowChart : ∀ z ∈ C.source, C z = Φ (i z.1, τ z))
    (B : OpenPartialHomeomorph D N)
    (hB : ContMDiffOn (Model D) (Model F) ∞ B B.source)
    (hBi : ContMDiffOn (Model F) (Model D) ∞ B.symm B.target) :
    ∃ T : OpenPartialHomeomorph (D × ℝ) M,
      T.source = B.source ×ˢ Ioo l u ∧
      ContMDiffOn ((Model D).prod R) (Model E) ∞ T T.source ∧
      ContMDiffOn (Model E) ((Model D).prod R) ∞ T.symm T.target ∧
      (∀ z, T z = C (B z.1, z.2)) ∧
      (∀ z ∈ T.source, f (T z) = z.2) ∧
      (∀ x, T (x, b) = i (B x)) ∧
      ∀ x ∈ B.source, ∀ s t, s ∈ Ioo l u → t ∈ Ioo l u →
        Φ (T (x, s), τ (B x, t) - τ (B x, s)) = T (x, t) := by
  let J := OpenPartialHomeomorph.ofSet (Ioo l u) isOpen_Ioo
  let Q := B.prod J
  let T := Q.trans C
  have hQSource : Q.source = B.source ×ˢ Ioo l u := rfl
  have hQTarget : Q.target = B.target ×ˢ Ioo l u := rfl
  have hQ (z : D × ℝ) : Q z = (B z.1, z.2) := rfl
  have hQi (z : N × ℝ) : Q.symm z = (B.symm z.1, z.2) := rfl
  have hTS : T.source = Q.source := by
    apply Subset.antisymm inter_subset_left
    intro z hz
    refine ⟨hz, ?_⟩
    change Q z ∈ C.source
    rw [hCS, hQ]
    exact ⟨mem_univ _, hz.2⟩
  have hQFst : MapsTo Prod.fst Q.source B.source := fun _ hz => hz.1
  have hQiFst : MapsTo Prod.fst Q.target B.target := fun _ hz => hz.1
  have hQSm : ContMDiffOn ((Model D).prod R) ((Model F).prod R) ∞ Q Q.source :=
    (hB.comp contMDiff_fst.contMDiffOn hQFst).prodMk contMDiff_snd.contMDiffOn
  have hQInv : ContMDiffOn ((Model F).prod R) ((Model D).prod R) ∞ Q.symm Q.target :=
    (hBi.comp contMDiff_fst.contMDiffOn hQiFst).prodMk contMDiff_snd.contMDiffOn
  have hT : ContMDiffOn ((Model D).prod R) (Model E) ∞ T T.source :=
    hC.comp (hQSm.mono inter_subset_left) inter_subset_right
  have hTi : ContMDiffOn (Model E) ((Model D).prod R) ∞ T.symm T.target :=
    hQInv.comp (hCi.mono inter_subset_left) inter_subset_right
  refine ⟨T, hTS.trans hQSource, hT, hTi, fun _ => rfl, fun z hz => hHeight (Q z) hz.2, fun x => hBase (B x), ?_⟩
  intro x hx s t hs ht
  have hIn (r : ℝ) (hr : r ∈ Ioo l u) : (B x, r) ∈ C.source :=
    hCS.symm ▸ ⟨mem_univ _, hr⟩
  change Φ (C (B x, s), τ (B x, t) - τ (B x, s)) = C (B x, t)
  rw [hFlowChart _ (hIn s hs), hFlowChart _ (hIn t ht), ← hAdd]
  rw [show τ (B x, s) + (τ (B x, t) - τ (B x, s)) = τ (B x, t) by ring]

end

end Uniruledness.AbelianCover
