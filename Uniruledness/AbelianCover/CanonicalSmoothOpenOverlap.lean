import Uniruledness.AbelianCover.LocalDiffeomorphismOpenRange
import Uniruledness.AbelianCover.OpenSubsetLocalDiffeomorph
import Uniruledness.AbelianCover.OpenOverlapDiffeomorphism

/-! The images of two injective local diffeomorphisms determine their
smooth overlap, including its full open source and target. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

universe u

variable {E F M N P : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace E N]
  [TopologicalSpace P] [ChartedSpace F P]

private abbrev J (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] := 𝓘(ℝ, V)

/-- Convert an injective local diffeomorphism into a smooth open
partial equivalence with full source. -/
def IsLocalDiffeomorph.partialDiffeomorphOfInjective [Nonempty M] {f : M → P}
    (hf : IsLocalDiffeomorph (J E) (J F) ∞ f) (hInj : Injective f) :
    PartialDiffeomorph (J E) (J F) M P ∞ :=
  let D := IsLocalDiffeomorph.diffeomorphToOpenRange hf hInj
  let hU : Nonempty hf.image := ⟨D (Classical.choice inferInstance)⟩
  D.toPartialDiffeomorph.trans (opensInclusion_partialDiffeomorph (I := J F) hf.image hU)

private theorem localDiffeomorph_partialDiffeomorph_full_source [Nonempty M] {f : M → P}
    (hf : IsLocalDiffeomorph (J E) (J F) ∞ f) (hInj : Injective f) :
    (IsLocalDiffeomorph.partialDiffeomorphOfInjective hf hInj).source = univ := by
  let D := IsLocalDiffeomorph.diffeomorphToOpenRange hf hInj
  ext x
  change (x ∈ univ ∧ D x ∈ (univ : Set hf.image)) ↔ x ∈ univ
  simp

private theorem localDiffeomorph_partialDiffeomorph_target [Nonempty M] {f : M → P}
    (hf : IsLocalDiffeomorph (J E) (J F) ∞ f) (hInj : Injective f) :
    (IsLocalDiffeomorph.partialDiffeomorphOfInjective hf hInj).target = range f := by
  let T := (IsLocalDiffeomorph.partialDiffeomorphOfInjective hf hInj).toOpenPartialHomeomorph
  change T.target = range f
  rw [← T.image_source_eq_target, show T.source = univ from localDiffeomorph_partialDiffeomorph_full_source hf hInj,
    image_univ]
  rfl

set_option maxHeartbeats 6200000 in
/-- Two injective smooth local diffeomorphisms covering a manifold
give a canonical overlap presentation of that manifold. -/
theorem exists_openOverlapGlue_diffeomorph_of_covering_local_diffeomorphs
    [IsManifold (J E) ∞ M] [IsManifold (J E) ∞ N] [Nonempty M] [Nonempty N]
    (f : M → P) (g : N → P) (hf : Injective f) (hg : Injective g)
    (hfD : IsLocalDiffeomorph (J E) (J F) ∞ f) (hgD : IsLocalDiffeomorph (J E) (J F) ∞ g)
    (hCover : ∀ z : P, z ∈ range f ∪ range g) :
    ∃ e : OpenPartialHomeomorph M N,
      e.source = f ⁻¹' range g ∧ e.target = g ⁻¹' range f ∧
      (∀ x y, f x = g y ↔ x ∈ e.source ∧ e x = y) ∧
      ∃ (he : ContMDiffOn (J E) (J E) ∞ e e.source)
        (hei : ContMDiffOn (J E) (J E) ∞ e.symm e.target),
        letI := openOverlapChartedSpace (E := E) e
        letI := openOverlapGlue_isManifold e he hei
        ∃ D : OpenOverlapGlue e ≃ₘ^∞⟮J E, J F⟯ P,
          (∀ x, D (openOverlapGlueInl e x) = f x) ∧ (∀ y, D (openOverlapGlueInr e y) = g y) := by
  let A := IsLocalDiffeomorph.partialDiffeomorphOfInjective hfD hf
  let B := IsLocalDiffeomorph.partialDiffeomorphOfInjective hgD hg
  let T := A.trans B.symm
  let e := T.toOpenPartialHomeomorph
  have hAf : (A : M → P) = f := rfl
  have hBg : (B : N → P) = g := rfl
  have hAS : A.source = univ := localDiffeomorph_partialDiffeomorph_full_source hfD hf
  have hBS : B.source = univ := localDiffeomorph_partialDiffeomorph_full_source hgD hg
  have hAT : A.target = range f := localDiffeomorph_partialDiffeomorph_target hfD hf
  have hBT : B.target = range g := localDiffeomorph_partialDiffeomorph_target hgD hg
  have hS : e.source = f ⁻¹' range g := by
    change A.source ∩ A ⁻¹' B.target = f ⁻¹' range g
    rw [hAS, hBT, hAf, univ_inter]
  have hT : e.target = g ⁻¹' range f := by
    change B.source ∩ B ⁻¹' A.target = g ⁻¹' range f
    rw [hBS, hAT, hBg, univ_inter]
  have hEq (x : M) (y : N) : f x = g y ↔ x ∈ e.source ∧ e x = y := by
    constructor
    · intro h
      have hx : A x = B y := h
      refine ⟨hS.symm ▸ ⟨y, h.symm⟩, ?_⟩
      change B.symm (A x) = y
      rw [hx]
      exact B.left_inv (hBS.symm ▸ mem_univ y)
    · rintro ⟨hx, rfl⟩
      change A x = B (B.symm (A x))
      exact (B.right_inv hx.2).symm
  exact ⟨e, hS, hT, hEq, T.contMDiffOn_toFun, T.contMDiffOn_invFun,
    exists_openOverlapGlue_diffeomorph_of_open_cover e T.contMDiffOn_toFun T.contMDiffOn_invFun
      f g hf hg hfD hgD hEq hCover⟩

/-- Two smooth manifolds with the same open-cover gluing data are
diffeomorphic by the map fixed on each of the two pieces. -/
theorem exists_diffeomorph_of_matching_local_diffeomorph_covers
    [IsManifold (J E) ∞ M] [IsManifold (J E) ∞ N] [Nonempty M] [Nonempty N]
    {G Q : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace Q] [ChartedSpace G Q]
    (f : M → P) (g : N → P) (f' : M → Q) (g' : N → Q)
    (hf : Injective f) (hg : Injective g) (hf' : Injective f') (hg' : Injective g')
    (hfD : IsLocalDiffeomorph (J E) (J F) ∞ f) (hgD : IsLocalDiffeomorph (J E) (J F) ∞ g)
    (hfD' : IsLocalDiffeomorph (J E) (J G) ∞ f') (hgD' : IsLocalDiffeomorph (J E) (J G) ∞ g')
    (hCover : ∀ z : P, z ∈ range f ∪ range g) (hCover' : ∀ z : Q, z ∈ range f' ∪ range g')
    (hRel : ∀ x y, f x = g y ↔ f' x = g' y) :
    ∃ D : P ≃ₘ^∞⟮J F, J G⟯ Q, (∀ x, D (f x) = f' x) ∧ (∀ y, D (g y) = g' y) := by
  obtain ⟨e, _, _, hGraph, he, hei, D, hLeft, hRight⟩ :=
    exists_openOverlapGlue_diffeomorph_of_covering_local_diffeomorphs f g hf hg hfD hgD hCover
  let := openOverlapChartedSpace (E := E) e
  let := openOverlapGlue_isManifold e he hei
  obtain ⟨D', hLeft', hRight'⟩ := exists_openOverlapGlue_diffeomorph_of_open_cover e he hei f' g' hf' hg'
    hfD' hgD' (fun x y => (hRel x y).symm.trans (hGraph x y)) hCover'
  refine ⟨D.symm.trans D', ?_, ?_⟩
  · intro x
    change D' (D.symm (f x)) = f' x
    rw [← hLeft x, D.symm_apply_apply, hLeft']
  · intro y
    change D' (D.symm (g y)) = g' y
    rw [← hRight y, D.symm_apply_apply, hRight']

end

end Uniruledness.AbelianCover
