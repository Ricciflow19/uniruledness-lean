import Uniruledness.AbelianCover.FramedCircleFamilySurgeryCover

/-! Read an indexed family of framed surgeries from an open gluing
with a disjoint union of caps, possibly in different linear coordinates. -/

namespace Uniruledness.AbelianCover

open Function Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)

variable {M Y N P E ι : Type} [TopologicalSpace M] [TopologicalSpace Y]
  [TopologicalSpace N] [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ChartedSpace E N] [ChartedSpace E P] [IsManifold (J E) ∞ N] [IsManifold (J E) ∞ P]
  {n : ℕ} [ChartedSpace (Euc (n + 2)) M] [ChartedSpace (Euc (n + 2)) Y]
  {A : ι → FramedInteriorCircleTube (J (Euc (n + 2))) M (n + 1)} {a b : ℝ} {U : Opens M}

set_option maxHeartbeats 13000000 in
/-- The exact annulus graph identifies an open gluing, in any linear
coordinates, with the indexed framed surgery attachments. -/
theorem exists_framedCircleFamilySurgeryCover_of_openOverlapGlue
    (e : OpenPartialHomeomorph N (Σ _ : ι, P))
    (F : U ≃ₘ^∞⟮J (Euc (n + 2)), J E⟯ N) :
    letI := circleSurgeryCapEuclideanChartedSpace n b
    letI := circleSurgeryCap_isManifold n b
    letI : ChartedSpace E (Σ _ : ι, P) := sigmaManifoldChartedSpace
    letI : IsManifold (J E) ∞ (Σ _ : ι, P) := sigmaManifold_isManifold
    ∀ (C : circleSurgeryCap n b ≃ₘ^∞⟮J (Euc (n + 2)), J E⟯ P)
      (he : ContMDiffOn (J E) (J E) ∞ e e.source)
      (hei : ContMDiffOn (J E) (J E) ∞ e.symm e.target),
      letI := openOverlapChartedSpace (E := E) e
      letI := openOverlapGlue_isManifold e he hei
      ∀ (G : OpenOverlapGlue e ≃ₘ^∞⟮J E, J (Euc (n + 2))⟯ Y),
      (∀ x (i : ι) y, F x ∈ e.source ∧ e (F x) = ⟨i, C y⟩ ↔
        FramedCircleAnnulusRel (A i) a b x.val y.val) →
      ∃ S : FramedCircleFamilySurgeryCover A a b U Y,
        (∀ x, S.exterior x = G (openOverlapGlueInl e (F x))) ∧
        ∀ i y, S.cap i y = G (openOverlapGlueInr e ⟨i, C y⟩) := by
  let K := circleSurgeryCap n b
  let := circleSurgeryCapEuclideanChartedSpace n b
  let := circleSurgeryCap_isManifold n b
  let := sigmaManifoldChartedSpace (E := E) (X := fun _ : ι => P)
  let := sigmaManifold_isManifold (E := E) (X := fun _ : ι => P)
  intro C he hei
  let := openOverlapChartedSpace (E := E) e
  let := openOverlapGlue_isManifold e he hei
  intro G hAnn
  let l := openOverlapGlueInl e
  let r := openOverlapGlueInr e
  let f (x : U) := G (l (F x))
  let k (i : ι) (y : K) := G (r ⟨i, C y⟩)
  have hl := (openOverlapGlueInl_isOpenEmbedding e).injective
  have hr := (openOverlapGlueInr_isOpenEmbedding e).injective
  obtain ⟨hlD, hrD⟩ := openOverlapGlue_isLocalDiffeomorph_inclusions e he hei
  have hFD : IsLocalDiffeomorph (J (Euc (n + 2))) (J (Euc (n + 2))) ∞ f := fun x =>
    ((F.isLocalDiffeomorph x).comp _ _ (hlD (F x))).comp _ _ (G.isLocalDiffeomorph (l (F x)))
  have hK (i : ι) : Injective (k i) := fun _ _ h =>
    C.injective (congrArg (fun z : Σ _ : ι, P => z.2) (hr (G.injective h)))
  have hKD (i : ι) : IsLocalDiffeomorph (J (Euc (n + 2))) (J (Euc (n + 2))) ∞ (k i) := by
    intro y
    have hI := sigmaManifold_isLocalDiffeomorph_mk (E := E) (X := fun _ : ι => P) i (C y)
    exact (((C.isLocalDiffeomorph y).comp _ _ hI).comp _ _ (hrD ⟨i, C y⟩)).comp _ _
      (G.isLocalDiffeomorph (r ⟨i, C y⟩))
  have hGraph (i : ι) (x : U) (y : K) :
      f x = k i y ↔ FramedCircleAnnulusRel (A i) a b x.val y.val :=
    (show G (l (F x)) = G (r ⟨i, C y⟩) ↔ l (F x) = r ⟨i, C y⟩ from G.injective.eq_iff).trans
      ((openOverlapGlueInl_eq_inr_iff e (F x) ⟨i, C y⟩).trans (hAnn x i y))
  refine ⟨⟨f, k, G.injective.comp (hl.comp F.injective), hK, hFD, hKD, hGraph, ?_, ?_⟩,
    fun _ => rfl, fun _ _ => rfl⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro z ⟨x, rfl⟩ ⟨y, hy⟩
    exact hij (congrArg Sigma.fst (hr (G.injective hy))).symm
  · intro z
    obtain ⟨w, rfl⟩ := G.surjective z
    rcases openOverlapGlue_cover e w with ⟨x, rfl⟩ | ⟨⟨i, y⟩, rfl⟩
    · obtain ⟨x, rfl⟩ := F.surjective x
      exact Or.inl (mem_range_self x)
    · obtain ⟨y, rfl⟩ := C.surjective y
      exact Or.inr (mem_iUnion.mpr ⟨i, mem_range_self y⟩)

end

end Uniruledness.AbelianCover
