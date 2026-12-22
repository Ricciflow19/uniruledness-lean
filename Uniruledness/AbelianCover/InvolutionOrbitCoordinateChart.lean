import Uniruledness.AbelianCover.InvolutionQuotientTopology
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Open quotient charts from invariant local coordinate functions
-/

namespace Uniruledness.AbelianCover

open Function Set Topology TopologicalSpace

noncomputable section

variable {X V : Type*} [TopologicalSpace X] [TopologicalSpace V]
  (σ : X → X) (hσ : Involutive σ) (hCont : Continuous σ)

private abbrev Q := InvolutionOrbitSpace σ hσ
private abbrev q := involutionOrbitMap σ hσ

/-- The image of an open point-space subset is open in the orbit space. -/
def involutionOrbitOpenImage (U : Opens X) : Opens (Q σ hσ) :=
  ⟨q σ hσ '' U, involutionOrbitMap_isOpenMap σ hσ hCont U U.isOpen⟩

/-- The orbit projection restricted to an open domain, valued in its open image. -/
def involutionOrbitOpenProjection (U : Opens X) (x : U) : involutionOrbitOpenImage σ hσ hCont U :=
  ⟨q σ hσ x.val, mem_image_of_mem _ x.property⟩

theorem involutionOrbitOpenProjection_surjective (U : Opens X) :
    Surjective (involutionOrbitOpenProjection σ hσ hCont U) := by
  intro p
  obtain ⟨x, hx, he⟩ := p.property
  exact ⟨⟨x, hx⟩, Subtype.ext he⟩

theorem involutionOrbitOpenProjection_continuous (U : Opens X) :
    Continuous (involutionOrbitOpenProjection σ hσ hCont U) :=
  ((involutionOrbitMap_continuous σ hσ).comp continuous_subtype_val).subtype_mk _

theorem involutionOrbitOpenProjection_isOpenMap (U : Opens X) :
    IsOpenMap (involutionOrbitOpenProjection σ hσ hCont U) := by
  let π := involutionOrbitOpenProjection σ hσ hCont U
  intro W hW
  have hOpen : IsOpen ((fun x : U => q σ hσ x.val) '' W) :=
    ((involutionOrbitMap_isOpenMap σ hσ hCont).domRestrict U.isOpen) W hW
  have hEq : π '' W = Subtype.val ⁻¹' ((fun x : U => q σ hσ x.val) '' W) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, hEq⟩
      exact ⟨x, hx, Subtype.ext hEq⟩
  rw [hEq]
  exact hOpen.preimage continuous_subtype_val

theorem involutionOrbitOpenProjection_isQuotientMap (U : Opens X) :
    IsQuotientMap (involutionOrbitOpenProjection σ hσ hCont U) :=
  (involutionOrbitOpenProjection_isOpenMap σ hσ hCont U).isQuotientMap
    (involutionOrbitOpenProjection_continuous σ hσ hCont U)
    (involutionOrbitOpenProjection_surjective σ hσ hCont U)

/-- Coordinates on an open domain that identify exactly the orbit pairs
and map openly into the local model. They can include fixed points. -/
structure InvolutionOrbitCoordinateData where
  domain : Opens X
  coordinates : domain → V
  continuous : Continuous coordinates
  isOpenMap : IsOpenMap coordinates
  fibers : ∀ x y : domain, coordinates x = coordinates y ↔ q σ hσ x.val = q σ hσ y.val

variable (A : InvolutionOrbitCoordinateData (V := V) σ hσ)

private abbrev openImage := involutionOrbitOpenImage σ hσ hCont A.domain

private abbrev openProjection := involutionOrbitOpenProjection σ hσ hCont A.domain

/-- The coordinate map descends to the actual open image of the domain in the orbit space. -/
def InvolutionOrbitCoordinateData.descend (y : openImage σ hσ hCont A) : V :=
  A.coordinates ((involutionOrbitOpenProjection_surjective σ hσ hCont A.domain y).choose)

theorem InvolutionOrbitCoordinateData.descend_projection (x : A.domain) :
    A.descend σ hσ hCont (openProjection σ hσ hCont A x) = A.coordinates x := by
  let y := openProjection σ hσ hCont A x
  let u := (involutionOrbitOpenProjection_surjective σ hσ hCont A.domain y).choose
  have hu := (involutionOrbitOpenProjection_surjective σ hσ hCont A.domain y).choose_spec
  exact (A.fibers u x).mpr (congrArg Subtype.val hu)

theorem InvolutionOrbitCoordinateData.descend_continuous :
    Continuous (A.descend σ hσ hCont) := by
  apply (involutionOrbitOpenProjection_isQuotientMap σ hσ hCont A.domain).continuous_iff.mpr
  have hEq : A.descend σ hσ hCont ∘ openProjection σ hσ hCont A = A.coordinates :=
    funext (A.descend_projection σ hσ hCont)
  rw [hEq]
  exact A.continuous

theorem InvolutionOrbitCoordinateData.descend_injective :
    Injective (A.descend σ hσ hCont) := by
  intro y z h
  obtain ⟨a, rfl⟩ := involutionOrbitOpenProjection_surjective σ hσ hCont A.domain y
  obtain ⟨b, rfl⟩ := involutionOrbitOpenProjection_surjective σ hσ hCont A.domain z
  have h' : A.coordinates a = A.coordinates b := by
    rwa [A.descend_projection σ hσ hCont, A.descend_projection σ hσ hCont] at h
  exact Subtype.ext ((A.fibers a b).mp h')

theorem InvolutionOrbitCoordinateData.descend_isOpenMap :
    IsOpenMap (A.descend σ hσ hCont) := by
  intro W hW
  let π := openProjection σ hσ hCont A
  have hEq : A.descend σ hσ hCont '' W = A.coordinates '' (π ⁻¹' W) := by
    ext v
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨a, rfl⟩ := involutionOrbitOpenProjection_surjective σ hσ hCont A.domain p
      exact ⟨a, hp, (A.descend_projection σ hσ hCont a).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨π a, ha, A.descend_projection σ hσ hCont a⟩
  rw [hEq]
  exact A.isOpenMap _ (hW.preimage (involutionOrbitOpenProjection_continuous σ hσ hCont A.domain))

/-- Invariant open coordinates identifying exactly the orbits induce an
open embedding of the associated open subset of the orbit space. -/
theorem InvolutionOrbitCoordinateData.descend_isOpenEmbedding :
    IsOpenEmbedding (A.descend σ hσ hCont) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (A.descend_continuous σ hσ hCont) (A.descend_injective σ hσ hCont) (A.descend_isOpenMap σ hσ hCont)

/-- The open coordinates induce an actual open partial homeomorphism on
the orbit space, even where its projection has a branch locus. -/
def InvolutionOrbitCoordinateData.chart (x : A.domain) : OpenPartialHomeomorph (Q σ hσ) V := by
  let U := openImage σ hσ hCont A
  let p : U := openProjection σ hσ hCont A x
  letI : Nonempty U := ⟨p⟩
  exact (U.openPartialHomeomorphSubtypeCoe ⟨p⟩).symm.trans
    ((A.descend_isOpenEmbedding σ hσ hCont).toOpenPartialHomeomorph _)

theorem InvolutionOrbitCoordinateData.chart_source (x : A.domain) :
    (A.chart σ hσ hCont x).source = q σ hσ '' A.domain := by
  let U := openImage σ hσ hCont A
  let p : U := openProjection σ hσ hCont A x
  letI : Nonempty U := ⟨p⟩
  let e := (A.descend_isOpenEmbedding σ hσ hCont).toOpenPartialHomeomorph _
  have hE : e.source = univ := (A.descend_isOpenEmbedding σ hσ hCont).toOpenPartialHomeomorph_source _
  change ((U.openPartialHomeomorphSubtypeCoe ⟨p⟩).symm.trans e).source = _
  rw [OpenPartialHomeomorph.trans_source, hE, preimage_univ, inter_univ,
    OpenPartialHomeomorph.symm_source, Opens.openPartialHomeomorphSubtypeCoe_target]
  rfl

/-- The original invariant coordinates agree with the quotient chart
at every point of its open domain. -/
theorem InvolutionOrbitCoordinateData.chart_apply (x y : A.domain) :
    A.chart σ hσ hCont x (q σ hσ y.val) = A.coordinates y := by
  let U := openImage σ hσ hCont A
  let p : U := openProjection σ hσ hCont A x
  let z : U := openProjection σ hσ hCont A y
  letI : Nonempty U := ⟨p⟩
  let e := U.openPartialHomeomorphSubtypeCoe ⟨p⟩
  have hz : z ∈ e.source := by exact mem_univ _
  have h : e.symm (q σ hσ y.val) = z := e.left_inv hz
  change A.descend σ hσ hCont (e.symm (q σ hσ y.val)) = A.coordinates y
  rw [h]
  exact A.descend_projection σ hσ hCont y

/-- The quotient chart has exactly the image of the invariant coordinates as target. -/
theorem InvolutionOrbitCoordinateData.chart_target (x : A.domain) :
    (A.chart σ hσ hCont x).target = range A.coordinates := by
  let c := A.chart σ hσ hCont x
  ext v
  constructor
  · intro hv
    have h := c.map_target hv
    rw [A.chart_source σ hσ hCont x] at h
    obtain ⟨y, hy, he⟩ := h
    let y' : A.domain := ⟨y, hy⟩
    refine ⟨y', ?_⟩
    rw [← A.chart_apply σ hσ hCont x y']
    change c (q σ hσ y) = v
    rw [he, c.right_inv hv]
  · rintro ⟨y, rfl⟩
    have h : q σ hσ y.val ∈ c.source := by
      rw [A.chart_source σ hσ hCont x]
      exact mem_image_of_mem _ y.property
    rw [← A.chart_apply σ hσ hCont x y]
    exact c.map_source h

end

end Uniruledness.AbelianCover
