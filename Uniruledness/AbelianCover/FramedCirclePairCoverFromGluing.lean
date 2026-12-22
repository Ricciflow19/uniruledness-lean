import Uniruledness.AbelianCover.FramedCirclePairCoverComparison

/-! Read a pair of framed surgeries from an open gluing with a
two-component cap, possibly in different linear model coordinates. -/

namespace Uniruledness.AbelianCover

open Function Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)

variable {M Y N P E : Type} [TopologicalSpace M] [TopologicalSpace Y]
  [TopologicalSpace N] [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ChartedSpace E N] [ChartedSpace E P] [IsManifold (J E) ∞ N] [IsManifold (J E) ∞ P]
  {n : ℕ} [ChartedSpace (Euc (n + 2)) M] [ChartedSpace (Euc (n + 2)) Y]
  {A B : FramedInteriorCircleTube (J (Euc (n + 2))) M (n + 1)} {a b : ℝ} {U : Opens M}

set_option maxHeartbeats 13000000 in
/-- The exact annulus graph identifies an open gluing, in any linear
coordinates, with the two framed surgery attachments. -/
theorem exists_framedCirclePairSurgeryCover_of_openOverlapGlue
    (e : OpenPartialHomeomorph N (Σ _ : Bool, P))
    (F : U ≃ₘ^∞⟮J (Euc (n + 2)), J E⟯ N) :
    letI := circleSurgeryCapEuclideanChartedSpace n b
    letI := circleSurgeryCap_isManifold n b
    letI : ChartedSpace E (Σ _ : Bool, P) := sigmaManifoldChartedSpace
    letI : IsManifold (J E) ∞ (Σ _ : Bool, P) := sigmaManifold_isManifold
    ∀ (C : circleSurgeryCap n b ≃ₘ^∞⟮J (Euc (n + 2)), J E⟯ P)
      (he : ContMDiffOn (J E) (J E) ∞ e e.source)
      (hei : ContMDiffOn (J E) (J E) ∞ e.symm e.target),
      letI := openOverlapChartedSpace (E := E) e
      letI := openOverlapGlue_isManifold e he hei
      ∀ (G : OpenOverlapGlue e ≃ₘ^∞⟮J E, J (Euc (n + 2))⟯ Y),
      (∀ x (i : Bool) y, F x ∈ e.source ∧ e (F x) = ⟨i, C y⟩ ↔
        FramedCircleAnnulusRel (if i then B else A) a b x.val y.val) →
      ∃ S : FramedCirclePairSurgeryCover A B a b U Y,
        (∀ x, S.exterior x = G (openOverlapGlueInl e (F x))) ∧
        (∀ y, S.firstCap y = G (openOverlapGlueInr e ⟨false, C y⟩)) ∧
        ∀ y, S.secondCap y = G (openOverlapGlueInr e ⟨true, C y⟩) := by
  let K := circleSurgeryCap n b
  let := circleSurgeryCapEuclideanChartedSpace n b
  let := circleSurgeryCap_isManifold n b
  let := sigmaManifoldChartedSpace (E := E) (X := fun _ : Bool => P)
  let := sigmaManifold_isManifold (E := E) (X := fun _ : Bool => P)
  intro C he hei
  let := openOverlapChartedSpace (E := E) e
  let := openOverlapGlue_isManifold e he hei
  intro G hAnn
  let l := openOverlapGlueInl e
  let r := openOverlapGlueInr e
  let f (x : U) := G (l (F x))
  let k (i : Bool) (y : K) := G (r ⟨i, C y⟩)
  have hl := (openOverlapGlueInl_isOpenEmbedding e).injective
  have hr := (openOverlapGlueInr_isOpenEmbedding e).injective
  obtain ⟨hlD, hrD⟩ := openOverlapGlue_isLocalDiffeomorph_inclusions e he hei
  have hFD : IsLocalDiffeomorph (J (Euc (n + 2))) (J (Euc (n + 2))) ∞ f := fun x =>
    ((F.isLocalDiffeomorph x).comp _ _ (hlD (F x))).comp _ _ (G.isLocalDiffeomorph (l (F x)))
  have hK (i : Bool) : Injective (k i) := fun _ _ h =>
    C.injective (congrArg (fun z : Σ _ : Bool, P => z.2) (hr (G.injective h)))
  have hKD (i : Bool) : IsLocalDiffeomorph (J (Euc (n + 2))) (J (Euc (n + 2))) ∞ (k i) := by
    intro y
    have hI := sigmaManifold_isLocalDiffeomorph_mk (E := E) (X := fun _ : Bool => P) i (C y)
    exact (((C.isLocalDiffeomorph y).comp _ _ hI).comp _ _ (hrD ⟨i, C y⟩)).comp _ _
      (G.isLocalDiffeomorph (r ⟨i, C y⟩))
  have hGraph (i : Bool) (x : U) (y : K) :
      f x = k i y ↔ FramedCircleAnnulusRel (if i then B else A) a b x.val y.val :=
    (show G (l (F x)) = G (r ⟨i, C y⟩) ↔ l (F x) = r ⟨i, C y⟩ from G.injective.eq_iff).trans
      ((openOverlapGlueInl_eq_inr_iff e (F x) ⟨i, C y⟩).trans (hAnn x i y))
  refine ⟨⟨f, k false, k true, G.injective.comp (hl.comp F.injective), hK _, hK _,
    hFD, hKD _, hKD _, hGraph false, hGraph true, ?_, ?_⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · apply Set.disjoint_left.mpr
    rintro z ⟨x, rfl⟩ ⟨y, hy⟩
    have h := congrArg Sigma.fst (hr (G.injective hy))
    cases h
  · intro z
    obtain ⟨w, rfl⟩ := G.surjective z
    rcases openOverlapGlue_cover e w with ⟨x, rfl⟩ | ⟨⟨i, y⟩, rfl⟩
    · obtain ⟨x, rfl⟩ := F.surjective x
      exact Or.inl (mem_range_self x)
    · obtain ⟨y, rfl⟩ := C.surjective y
      cases i
      · exact Or.inr (Or.inl (mem_range_self y))
      · exact Or.inr (Or.inr (mem_range_self y))

end

end Uniruledness.AbelianCover
