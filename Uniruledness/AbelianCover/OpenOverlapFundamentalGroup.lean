import Uniruledness.AbelianCover.OpenOverlapGluing
import Uniruledness.AbelianCover.OpenCoverSimplyConnectedPiece
import Uniruledness.AbelianCover.SimplyConnectedChartCover
import Uniruledness.AbelianCover.SimplyConnectedCapFundamentalGroupKernel

/-! A simply connected cap in an open-overlap gluing contributes no
new fundamental group generators. -/

namespace Uniruledness.AbelianCover

open Function Set Topology Path.Homotopic.Quotient

noncomputable section

universe u

variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

/-- The intersection of the two canonical pieces is precisely the
image of the gluing domain. -/
theorem openOverlapGlue_inter_ranges_eq (e : OpenPartialHomeomorph M N) :
    range (openOverlapGlueInl e) ∩ range (openOverlapGlueInr e) =
      openOverlapGlueInl e '' e.source := by
  ext z
  constructor
  · rintro ⟨⟨x, hx⟩, y, hy⟩
    exact ⟨x, ((openOverlapGlueInl_eq_inr_iff e x y).mp (hx.trans hy.symm)).1, hx⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨mem_range_self x,
      ⟨e x, ((openOverlapGlueInl_eq_inr_iff e x (e x)).mpr ⟨hx, rfl⟩).symm⟩⟩

set_option maxHeartbeats 6400000 in
/-- A path-connected old piece surjects on the fundamental group of
the gluing if the new piece is simply connected and the overlap is
path connected. -/
theorem openOverlapGlue_fundamentalGroup_surjective_of_simplyConnectedRight
    (e : OpenPartialHomeomorph M N) [PathConnectedSpace M] [SimplyConnectedSpace N]
    (he : IsPathConnected e.source) (x : M) (hx : x ∈ e.source) :
    Surjective (FundamentalGroup.map
      (⟨openOverlapGlueInl e, (openOverlapGlueInl_isOpenEmbedding e).continuous⟩ :
        C(M, OpenOverlapGlue e)) x) := by
  let f := openOverlapGlueInl e
  let g := openOverlapGlueInr e
  let hf := openOverlapGlueInl_isOpenEmbedding e
  let hg := openOverlapGlueInr_isOpenEmbedding e
  let U := range f
  let V := range g
  let DU : M ≃ₜ U := hf.isEmbedding.toHomeomorph
  let DV : N ≃ₜ V := hg.isEmbedding.toHomeomorph
  have hU : IsPathConnected U := by
    rw [isPathConnected_iff_pathConnectedSpace]
    exact DU.pathConnectedSpace
  have hV : IsSimplyConnected V := DV.symm.toHomotopyEquiv.simplyConnectedSpace
  have hCover : U ∪ V = univ := by
    apply eq_univ_of_forall
    exact openOverlapGlue_cover e
  have hUV : IsPathConnected (U ∩ V) := by
    rw [openOverlapGlue_inter_ranges_eq]
    exact he.image hf.continuous
  let o : ↥(U ∩ V) := ⟨f x, mem_range_self x,
    ⟨e x, ((openOverlapGlueInl_eq_inr_iff e x (e x)).mpr ⟨hx, rfl⟩).symm⟩⟩
  have h := fundamentalGroup_map_surjective_of_openCover_simplyConnectedRight
    hf.isOpen_range hg.isOpen_range hCover hU hV hUV o
  intro a
  obtain ⟨b, hb⟩ := h a
  obtain ⟨q, hq⟩ := Quotient.exists_rep (FundamentalGroup.toPath b)
  have hqB : FundamentalGroup.fromPath (mk q) = b := congrArg FundamentalGroup.fromPath hq
  let p : Path x x := (q.map DU.symm.continuous).cast (DU.symm_apply_apply x).symm (DU.symm_apply_apply x).symm
  refine ⟨FundamentalGroup.fromPath (mk p), ?_⟩
  change FundamentalGroup.fromPath (mk (p.map hf.continuous)) = a
  rw [← hb, ← hqB]
  apply congrArg (fun q' => FundamentalGroup.fromPath (mk q'))
  apply DFunLike.ext
  intro t
  change f (DU.symm (q t)) = (q t).1
  exact congrArg Subtype.val (DU.apply_symm_apply (q t))

/-- Gluing two simply connected pieces along a path-connected overlap
gives a simply connected space. -/
theorem openOverlapGlue_simplyConnected_of_simplyConnected_pieces
    (e : OpenPartialHomeomorph M N) [SimplyConnectedSpace M] [SimplyConnectedSpace N]
    (he : IsPathConnected e.source) : SimplyConnectedSpace (OpenOverlapGlue e) := by
  let f := openOverlapGlueInl e
  let g := openOverlapGlueInr e
  let hf := openOverlapGlueInl_isOpenEmbedding e
  let hg := openOverlapGlueInr_isOpenEmbedding e
  let A : Bool → Set (OpenOverlapGlue e) := fun b => if b then range g else range f
  have hI : IsPathConnected (A false ∩ A true) := by
    change IsPathConnected (range f ∩ range g)
    rw [openOverlapGlue_inter_ranges_eq]
    exact he.image hf.continuous
  have hS (b : Bool) : IsSimplyConnected (A b) := by
    cases b
    · exact hf.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
    · exact hg.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨o, ho⟩ := hI.nonempty
  refine simplyConnectedSpace_of_commonPoint_chartCover A ?_ ?_ hS ?_ o ?_
  · intro b
    cases b
    · exact hf.isOpen_range
    · exact hg.isOpen_range
  · intro z
    rcases openOverlapGlue_cover e z with hf' | hg'
    · exact ⟨false, hf'⟩
    · exact ⟨true, hg'⟩
  · intro b b'
    cases b <;> cases b'
    · rw [inter_self]
      exact (hS false).isPathConnected
    · exact hI
    · rwa [inter_comm]
    · rw [inter_self]
      exact (hS true).isPathConnected
  · intro b
    cases b
    · exact ho.1
    · exact ho.2

/-- The fundamental group of the glued space is the quotient of the
left piece's group by the transported loops in the overlap when the
right piece is simply connected. -/
theorem openOverlapGlue_fundamentalGroup_quotient_of_simplyConnectedRight
    (e : OpenPartialHomeomorph M N) [PathConnectedSpace M] [SimplyConnectedSpace N]
    (he : IsPathConnected e.source) (x : M) (hx : x ∈ e.source) :
    let f := openOverlapGlueInl e
    let g := openOverlapGlueInr e
    let U := range f
    let V := range g
    let o : U := ⟨f x, mem_range_self x⟩
    let K := Subgroup.normalClosure (denseChartBasedLoops U (fun _ : Unit => V) o)
    ∃ D : (FundamentalGroup U o ⧸ K) ≃* FundamentalGroup (OpenOverlapGlue e) (f x),
      ∀ z, D (QuotientGroup.mk' K z) =
        FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, OpenOverlapGlue e)) o z := by
  let f := openOverlapGlueInl e
  let g := openOverlapGlueInr e
  let hf := openOverlapGlueInl_isOpenEmbedding e
  let hg := openOverlapGlueInr_isOpenEmbedding e
  let U := range f
  let V := range g
  have hU : IsPathConnected U := isPathConnected_iff_pathConnectedSpace.mpr hf.isEmbedding.toHomeomorph.pathConnectedSpace
  have hV : IsSimplyConnected V := hg.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  have hCover : U ∪ V = univ := eq_univ_of_forall (openOverlapGlue_cover e)
  have hI : IsPathConnected (U ∩ V) := by
    rw [openOverlapGlue_inter_ranges_eq]
    exact he.image hf.continuous
  let o : ↥(U ∩ V) := ⟨f x, mem_range_self x,
    ⟨e x, ((openOverlapGlueInl_eq_inr_iff e x (e x)).mpr ⟨hx, rfl⟩).symm⟩⟩
  exact fundamentalGroup_quotient_of_openCover_simplyConnectedRight
    hf.isOpen_range hg.isOpen_range hCover hU hI hV o

end

end Uniruledness.AbelianCover
