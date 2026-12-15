import Mathlib.Topology.Gluing
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! Gluing two topological pieces along an open overlap. -/

namespace Uniruledness.AbelianCover

open CategoryTheory Filter Set TopologicalSpace Topology

noncomputable section

universe u

variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

private def overlapPieces (M N : Type u) [TopologicalSpace M] [TopologicalSpace N] : Bool → TopCat.{u}
  | false => TopCat.of M
  | true => TopCat.of N

private def overlapOpens (e : OpenPartialHomeomorph M N) : ∀ i, Bool → Opens (overlapPieces M N i)
  | false, false => ⊤
  | false, true => ⟨e.source, e.open_source⟩
  | true, false => ⟨e.target, e.open_target⟩
  | true, true => ⊤

private def overlapTransitions (e : OpenPartialHomeomorph M N) :
    ∀ i j, (Opens.toTopCat _).obj (overlapOpens e i j) ⟶ (Opens.toTopCat _).obj (overlapOpens e j i)
  | false, false => 𝟙 _
  | true, true => 𝟙 _
  | false, true => by
    change TopCat.of e.source ⟶ TopCat.of e.target
    exact TopCat.ofHom ⟨fun x => ⟨e x.val, e.map_source x.2⟩,
      (continuousOn_iff_continuous_domRestrict.mp e.continuousOn_toFun).subtype_mk _⟩
  | true, false => by
    change TopCat.of e.target ⟶ TopCat.of e.source
    exact TopCat.ofHom ⟨fun x => ⟨e.symm x.val, e.map_target x.2⟩,
      (continuousOn_iff_continuous_domRestrict.mp e.continuousOn_invFun).subtype_mk _⟩

private def openOverlapGlueData (e : OpenPartialHomeomorph M N) : TopCat.GlueData.{u} :=
  TopCat.GlueData.mk'.{u}
    { J := ULift.{u} Bool
      U := fun i => overlapPieces M N i.down
      V := fun i j => overlapOpens e i.down j.down
      t := fun i j => overlapTransitions e i.down j.down
      V_id := by rintro ⟨i⟩; cases i <;> rfl
      t_id := by rintro ⟨i⟩; cases i <;> rfl
      t_inter := by
        rintro ⟨i⟩ ⟨j⟩ ⟨k⟩ x hx
        cases i <;> cases j <;> cases k
        all_goals first | exact hx | exact Set.mem_univ _ | exact e.map_source x.2 | exact e.map_target x.2
      cocycle := by
        rintro ⟨i⟩ ⟨j⟩ ⟨k⟩ x hx
        cases i <;> cases j <;> cases k
        all_goals first | rfl | exact e.left_inv x.2 | exact e.right_inv x.2 }

/-- The space obtained by identifying an open overlap in two pieces. -/
abbrev OpenOverlapGlue (e : OpenPartialHomeomorph M N) : Type u :=
  ↥(openOverlapGlueData e).toGlueData.glued

/-- The left piece in the glued space. -/
def openOverlapGlueInl (e : OpenPartialHomeomorph M N) : M → OpenOverlapGlue e :=
  ⇑((openOverlapGlueData e).toGlueData.ι ⟨false⟩)

/-- The right piece in the glued space. -/
def openOverlapGlueInr (e : OpenPartialHomeomorph M N) : N → OpenOverlapGlue e :=
  ⇑((openOverlapGlueData e).toGlueData.ι ⟨true⟩)

theorem openOverlapGlueInl_isOpenEmbedding (e : OpenPartialHomeomorph M N) :
    IsOpenEmbedding (openOverlapGlueInl e) := (openOverlapGlueData e).ι_isOpenEmbedding ⟨false⟩

theorem openOverlapGlueInr_isOpenEmbedding (e : OpenPartialHomeomorph M N) :
    IsOpenEmbedding (openOverlapGlueInr e) := (openOverlapGlueData e).ι_isOpenEmbedding ⟨true⟩

theorem openOverlapGlue_cover (e : OpenPartialHomeomorph M N) (z : OpenOverlapGlue e) :
    z ∈ range (openOverlapGlueInl e) ∪ range (openOverlapGlueInr e) := by
  obtain ⟨i, x, hx⟩ := (openOverlapGlueData e).ι_jointly_surjective z
  rcases i with ⟨i⟩
  cases i with
  | false => exact Or.inl ⟨x, hx⟩
  | true => exact Or.inr ⟨x, hx⟩

/-- Representatives in the two different pieces are identified exactly
by the overlap homeomorphism. -/
theorem openOverlapGlueInl_eq_inr_iff (e : OpenPartialHomeomorph M N) (x : M) (y : N) :
    openOverlapGlueInl e x = openOverlapGlueInr e y ↔ x ∈ e.source ∧ e x = y := by
  refine ((openOverlapGlueData e).ι_eq_iff_rel ⟨false⟩ ⟨true⟩ x y).trans ?_
  change (∃ q : e.source, q.val = x ∧ e q.val = y) ↔ _
  constructor
  · rintro ⟨q, rfl, h⟩
    exact ⟨q.2, h⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, hx⟩, rfl, h⟩

/-- A closed overlap graph makes the gluing of two Hausdorff pieces
Hausdorff. The closed graph rules out a new pair of inseparable
points at the boundary of the overlap. -/
theorem openOverlapGlue_t2Space {e : OpenPartialHomeomorph M N} [T2Space M] [T2Space N]
    (hClosed : IsClosed {p : M × N | p.1 ∈ e.source ∧ e p.1 = p.2}) :
    T2Space (OpenOverlapGlue e) := by
  let f := openOverlapGlueInl e
  let g := openOverlapGlueInr e
  have hf := openOverlapGlueInl_isOpenEmbedding e
  have hg := openOverlapGlueInr_isOpenEmbedding e
  have hSame {X : Type u} [TopologicalSpace X] [T2Space X] (j : X → OpenOverlapGlue e)
      (hj : IsOpenEmbedding j) (x y : X) (hxy : j x ≠ j y) :
      ∃ U W : Set (OpenOverlapGlue e), IsOpen U ∧ IsOpen W ∧ j x ∈ U ∧ j y ∈ W ∧ Disjoint U W := by
    obtain ⟨U, W, hU, hW, hx, hy, hUW⟩ := t2_separation (fun h : x = y => hxy (congrArg j h))
    refine ⟨j '' U, j '' W, hj.isOpenMap _ hU, hj.isOpenMap _ hW, mem_image_of_mem _ hx, mem_image_of_mem _ hy, ?_⟩
    rw [Set.disjoint_left]
    rintro z ⟨u, hu, rfl⟩ ⟨w, hw, hwu⟩
    exact Set.disjoint_left.mp hUW hu ((hj.injective hwu) ▸ hw)
  have hCross (x : M) (y : N) (hxy : f x ≠ g y) :
      ∃ U W : Set (OpenOverlapGlue e), IsOpen U ∧ IsOpen W ∧ f x ∈ U ∧ g y ∈ W ∧ Disjoint U W := by
    let R := {p : M × N | p.1 ∈ e.source ∧ e p.1 = p.2}
    have hx : (x, y) ∈ Rᶜ := fun h => hxy ((openOverlapGlueInl_eq_inr_iff e x y).mpr h)
    have hNear : Rᶜ ∈ 𝓝 ((x, y) : M × N) := hClosed.isOpen_compl.mem_nhds hx
    rw [nhds_prod_eq] at hNear
    obtain ⟨U, hU, W, hW, hUW⟩ := Filter.mem_prod_iff.mp hNear
    obtain ⟨U', hSubU, hOpenU, hxU⟩ := mem_nhds_iff.mp hU
    obtain ⟨W', hSubW, hOpenW, hyW⟩ := mem_nhds_iff.mp hW
    refine ⟨f '' U', g '' W', hf.isOpenMap _ hOpenU, hg.isOpenMap _ hOpenW,
      mem_image_of_mem _ hxU, mem_image_of_mem _ hyW, ?_⟩
    rw [Set.disjoint_left]
    rintro z ⟨u, hu, rfl⟩ ⟨w, hw, heq⟩
    have hPair : (u, w) ∈ U ×ˢ W := ⟨hSubU hu, hSubW hw⟩
    have hRel : (u, w) ∈ R := (openOverlapGlueInl_eq_inr_iff e u w).mp heq.symm
    exact (hUW hPair) hRel
  refine ⟨?_⟩
  intro x y hxy
  rcases openOverlapGlue_cover e x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases openOverlapGlue_cover e y with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · exact hSame f hf x y hxy
  · exact hCross x y hxy
  · obtain ⟨U, W, hU, hW, hy, hx, hUW⟩ := hCross y x hxy.symm
    exact ⟨W, U, hW, hU, hx, hy, hUW.symm⟩
  · exact hSame g hg x y hxy

/-- Compact cores in the two pieces cover a compact glued space when
points outside either core are identified with points inside the
opposite core. -/
theorem openOverlapGlue_compactSpace (e : OpenPartialHomeomorph M N)
    {K : Set M} {L : Set N} (hK : IsCompact K) (hL : IsCompact L)
    (hLeft : ∀ x ∉ K, x ∈ e.source ∧ e x ∈ L)
    (hRight : ∀ y ∉ L, y ∈ e.target ∧ e.symm y ∈ K) :
    CompactSpace (OpenOverlapGlue e) := by
  let f := openOverlapGlueInl e
  let g := openOverlapGlueInr e
  have hUnion : f '' K ∪ g '' L = univ := by
    apply Set.eq_univ_of_forall
    intro z
    rcases openOverlapGlue_cover e z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · by_cases hx : x ∈ K
      · exact Or.inl (mem_image_of_mem f hx)
      · obtain ⟨hsrc, hmem⟩ := hLeft x hx
        exact Or.inr ⟨e x, hmem, ((openOverlapGlueInl_eq_inr_iff e x (e x)).mpr ⟨hsrc, rfl⟩).symm⟩
    · by_cases hy : y ∈ L
      · exact Or.inr (mem_image_of_mem g hy)
      · obtain ⟨htgt, hmem⟩ := hRight y hy
        exact Or.inl ⟨e.symm y, hmem, (openOverlapGlueInl_eq_inr_iff e (e.symm y) y).mpr
          ⟨e.map_target htgt, e.right_inv htgt⟩⟩
  exact ⟨hUnion ▸ (hK.image (openOverlapGlueInl_isOpenEmbedding e).continuous).union
    (hL.image (openOverlapGlueInr_isOpenEmbedding e).continuous)⟩

end

end Uniruledness.AbelianCover
