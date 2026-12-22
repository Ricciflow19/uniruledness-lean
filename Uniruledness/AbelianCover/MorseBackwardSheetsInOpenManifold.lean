import Uniruledness.AbelianCover.CountableMorseBackwardSheets
import Uniruledness.AbelianCover.RealLinearManifoldModel

/-! Restrict the countably many disk parametrizations of a
backward Morse sheet to an open submanifold. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

variable {D E V M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [ChartedSpace D M]

private abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := Model ℝ

set_option maxHeartbeats 5400000 in
/-- On an open submanifold, a backward limit sheet is a
countable union of smooth images of open subsets of
Euclidean space of dimension equal to the positive index. -/
theorem exists_euclidean_open_cover_of_morse_backward_sheet
    (c : OpenPartialHomeomorph M (E × V)) {p : M} (h₀ : c p = 0)
    (hci : ContMDiffOn (Model (E × V)) (Model D) ∞ c.symm c.target)
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model D).prod R) (Model D) ∞ Φ)
    (hZero : ∀ x, Φ (x, 0) = x) (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    {U : Set M} (hU : IsOpen U) (hpU : p ∈ U) (hUS : U ⊆ c.source)
    (hModel : ∀ z : E × V, ∀ {a b : ℝ}, (0 : ℝ) ∈ Ioo a b →
      (∀ t ∈ Ioo a b, quadraticMorseGradientFlow t z ∈ c.target ∧
        c.symm (quadraticMorseGradientFlow t z) ∈ U) →
      ∀ t ∈ Ioo a b, Φ (c.symm z, t) = c.symm (quadraticMorseGradientFlow t z))
    (G : Opens M) :
    let F := EuclideanSpace ℝ (Fin (finrank ℝ V))
    ∃ (B : ℕ → Opens F) (e : ∀ n, B n → G),
      (∀ n, ContMDiff (Model F) (Model D) ∞ (e n)) ∧
      {x : G | Tendsto (fun t => Φ (x.val, t)) atBot (𝓝 p)} = ⋃ n, range (e n) := by
  obtain ⟨r, _, hs, hCover⟩ :=
    exists_countable_smooth_cover_of_morse_backward_sheet c h₀ hci Φ hΦ hZero hAdd hU hpU hUS hModel
  let F := EuclideanSpace ℝ (Fin (finrank ℝ V))
  let A : Opens V := ⟨ball 0 r, isOpen_ball⟩
  let j (n : ℕ) (v : A) := Φ (c.symm (0, v.val), n)
  let L : V ≃L[ℝ] F := toEuclidean
  let S (n : ℕ) := (j n) ⁻¹' (G : Set M)
  have hS (n : ℕ) : IsOpen (S n) := G.isOpen.preimage (hs n).continuous
  let B (n : ℕ) : Opens F :=
    ⟨(L.symm : F → V) ⁻¹' (Subtype.val '' S n), (A.isOpenEmbedding'.isOpenMap _ (hS n)).preimage L.symm.continuous⟩
  have hVal (n : ℕ) (x : B n) : ∃ a : A, a ∈ S n ∧ a.val = L.symm x.val := x.property
  let k (n : ℕ) (x : B n) : A := ⟨L.symm x.val, by
    obtain ⟨y, _, hy⟩ := hVal n x
    exact hy ▸ y.property⟩
  have hK (n : ℕ) : ContMDiff (Model F) (Model V) ∞ (k n) :=
    (ContMDiff.subtypeVal_comp_iff A (k n)).mp
      (L.symm.contDiff.contMDiff.comp contMDiff_subtype_val)
  have hKG (n : ℕ) (x : B n) : j n (k n x) ∈ G := by
    obtain ⟨y, hy, hyEq⟩ := hVal n x
    have hEq : y = k n x := Subtype.ext hyEq
    exact hEq ▸ hy
  let e (n : ℕ) (x : B n) : G := ⟨j n (k n x), hKG n x⟩
  refine ⟨B, e, fun n => (ContMDiff.subtypeVal_comp_iff G (e n)).mp ((hs n).comp (hK n)), ?_⟩
  ext x
  constructor
  · intro hx
    have ht : x.val ∈ {y | Tendsto (fun t => Φ (y, t)) atBot (𝓝 p)} := hx
    rw [hCover] at ht
    obtain ⟨n, y, hy⟩ := mem_iUnion.mp ht
    have hyS : y ∈ S n := by
      change j n y ∈ G
      rw [show j n y = x.val from hy]
      exact x.property
    let w : B n := ⟨L y.val, ⟨y, hyS, (L.left_inv y.val).symm⟩⟩
    have hEq : k n w = y := Subtype.ext (L.left_inv y.val)
    exact mem_iUnion.mpr ⟨n, w, Subtype.ext (by change j n (k n w) = x.val; rw [hEq]; exact hy)⟩
  · intro hx
    obtain ⟨n, y, hy⟩ := mem_iUnion.mp hx
    have h : x.val ∈ ⋃ n, range (j n) :=
      mem_iUnion.mpr ⟨n, k n y, congrArg Subtype.val hy⟩
    change x.val ∈ {y | Tendsto (fun t => Φ (y, t)) atBot (𝓝 p)}
    rwa [hCover]

end

end Uniruledness.AbelianCover
