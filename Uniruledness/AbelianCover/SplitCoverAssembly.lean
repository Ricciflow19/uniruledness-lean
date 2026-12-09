import Mathlib.AlgebraicGeometry.PullbackCarrier
import Uniruledness.AbelianCover.SectionOpenCharts
import Uniruledness.AbelianCover.SplitCoverGenericLifts

/-!
# Assemble local sheets into a global split cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits

universe u

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Compatible global sections coming from a permutation of the sheets on
every split affine chart identify the cover with a coproduct of the base. -/
theorem splitCover_of_glued_sheets {X Y : Scheme.{u}} (p : Y ⟶ X)
    (I : Type u) (C : X.OpenCover)
    (e : ∀ i : C.I₀, pullback (C.f i) p ≅ ∐ fun _ : I => C.X i)
    (he : ∀ i : C.I₀, ∀ a : I,
      Sigma.ι _ a ≫ (e i).inv ≫ pullback.fst (C.f i) p = 𝟙 (C.X i))
    (s : I → (X ⟶ Y)) (hs : ∀ a, s a ≫ p = 𝟙 X)
    (ε : C.I₀ → I ≃ I)
    (hε : ∀ i a, C.f i ≫ s a = splitCoverChartSheet (e i) (ε i a)) :
    ∃ E : Y ≅ ∐ fun _ : I => X, ∀ a : I, Sigma.ι _ a ≫ E.inv ≫ p = 𝟙 X := by
  let localInclusion (i : C.I₀) (a : I) := Sigma.ι (fun _ : I => C.X i) a ≫ (e i).inv
  have hLocal (i : C.I₀) (a : I) : IsOpenImmersion (splitCoverChartSheet (e i) a) := by
    unfold splitCoverChartSheet
    infer_instance
  let _ (a : I) : IsOpenImmersion (s a) :=
    section_isOpenImmersion_of_charts p (s a) (hs a) C (fun i => (hε i a).symm ▸ hLocal i _)
  have hp (a : I) (x : X) : p (s a x) = x :=
    congrArg (fun f : X ⟶ X => f x) (hs a)
  have hDisjoint : Pairwise (fun a b : I => Disjoint (Set.range (s a)) (Set.range (s b))) := by
    intro a b hne
    refine Set.disjoint_iff_forall_ne.mpr ?_
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    have hy : x = y := (hp a x).symm.trans ((congrArg p hxy).trans (hp b y))
    subst y
    let i := C.idx x
    obtain ⟨z, hz⟩ := C.covers x
    have hxy₀ : s a (C.f i z) = s b (C.f i z) := by
      rwa [show C.f i z = x from hz]
    have hxy' : splitCoverChartSheet (e i) (ε i a) z = splitCoverChartSheet (e i) (ε i b) z := by
      simpa only [← Scheme.Hom.comp_apply, hε] using hxy₀
    have hPull : localInclusion i (ε i a) z = localInclusion i (ε i b) z :=
      (pullback.snd (C.f i) p).isOpenEmbedding.injective hxy'
    have hSigma : (⟨ε i a, z⟩ : Σ _ : I, C.X i) = ⟨ε i b, z⟩ := by
      apply (sigmaMk (fun _ : I => C.X i)).injective
      simpa only [sigmaMk_mk] using
        (e i).inv.isOpenEmbedding.injective (by simpa only [localInclusion, Scheme.Hom.comp_apply] using hPull)
    exact hne ((ε i).injective (congrArg Sigma.fst hSigma))
  let T := Sigma.desc s
  let _ : IsOpenImmersion T := isOpenImmersion_sigmaDesc _ s hDisjoint
  have hRange : T.opensRange = ⊤ := by
    apply top_unique
    intro y _
    let i := C.idx (p y)
    obtain ⟨x, hx⟩ := C.covers (p y)
    have hz : y ∈ Set.range (pullback.snd (C.f i) p) := by
      have hy : y ∈ Set.range (pullback.fst p (C.f i)) := by
        rw [Scheme.Pullback.range_fst]
        exact ⟨x, hx⟩
      obtain ⟨z, hz⟩ := hy
      refine ⟨(pullbackSymmetry p (C.f i)).hom z, ?_⟩
      rw [← Scheme.Hom.comp_apply, pullbackSymmetry_hom_comp_snd]
      exact hz
    obtain ⟨z, hz⟩ := hz
    obtain ⟨⟨b, x'⟩, hb⟩ := (sigmaMk (fun _ : I => C.X i)).surjective ((e i).hom z)
    have hz' : (e i).inv (Sigma.ι (fun _ : I => C.X i) b x') = z := by
      rw [← sigmaMk_mk, hb, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]
      rfl
    let a := (ε i).symm b
    have hb' : ε i a = b := (ε i).apply_symm_apply b
    refine ⟨Sigma.ι (fun _ : I => X) a (C.f i x'), ?_⟩
    change (Sigma.ι _ a ≫ T) (C.f i x') = y
    rw [Sigma.ι_comp_desc, ← Scheme.Hom.comp_apply, hε, hb']
    simpa only [splitCoverChartSheet, Scheme.Hom.comp_apply, hz'] using hz
  let _ : IsIso T := isIso_of_isOpenImmersion_of_opensRange_eq_top T hRange
  refine ⟨(asIso T).symm, fun a => ?_⟩
  change Sigma.ι _ a ≫ T ≫ p = _
  rw [← Category.assoc, Sigma.ι_comp_desc, hs]

end Uniruledness.AbelianCover
