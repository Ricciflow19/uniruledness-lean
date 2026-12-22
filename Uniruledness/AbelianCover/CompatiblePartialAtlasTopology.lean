import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# A topology from compatible local coordinate identifications

Local models may vary between charts. The chartwise topology is the
unique one making the overlapping coordinate identifications actual
open partial homeomorphisms.
-/

namespace Uniruledness.AbelianCover

open Set Function Topology TopologicalSpace

noncomputable section

variable {X ι : Type*} {H : ι → Type*} [∀ i, TopologicalSpace (H i)]

/-- A cover by partial coordinate equivalences, with open overlap
domains and continuous changes of coordinates. -/
structure CompatiblePartialAtlas (X : Type*) (H : ι → Type*) [∀ i, TopologicalSpace (H i)] where
  chart : ∀ i, PartialEquiv X (H i)
  cover : ∀ x, ∃ i, x ∈ (chart i).source
  open_target : ∀ i, IsOpen (chart i).target
  open_overlap : ∀ i j, IsOpen ((chart i).symm.trans (chart j)).source
  continuous_overlap : ∀ i j, ContinuousOn ((chart i).symm.trans (chart j))
    ((chart i).symm.trans (chart j)).source

namespace CompatiblePartialAtlas

variable (A : CompatiblePartialAtlas X H)

/-- Test openness in each coordinate model on its actual target. -/
@[instance_reducible]
def toTopologicalSpace : TopologicalSpace X where
  IsOpen S := ∀ i, IsOpen ((A.chart i).target ∩ (A.chart i).symm ⁻¹' S)
  isOpen_univ := by
    intro i
    simpa only [preimage_univ, inter_univ] using A.open_target i
  isOpen_inter := by
    intro S T hS hT i
    have he : (A.chart i).target ∩ (A.chart i).symm ⁻¹' (S ∩ T) =
        ((A.chart i).target ∩ (A.chart i).symm ⁻¹' S) ∩
          ((A.chart i).target ∩ (A.chart i).symm ⁻¹' T) := by
      ext x
      simp only [mem_inter_iff, mem_preimage]
      tauto
    rw [he]
    exact (hS i).inter (hT i)
  isOpen_sUnion := by
    intro C hC i
    have he : (A.chart i).target ∩ (A.chart i).symm ⁻¹' ⋃₀ C =
        ⋃ S ∈ C, (A.chart i).target ∩ (A.chart i).symm ⁻¹' S := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_sUnion, mem_iUnion]
      aesop
    rw [he]
    exact isOpen_iUnion (fun S => isOpen_iUnion (fun hS => hC S hS i))

theorem isOpen_chart_source (i : ι) :
    @IsOpen X A.toTopologicalSpace (A.chart i).source :=
  fun j => A.open_overlap j i

theorem image_in_chart_eq (i : ι) (S : Set (H i)) :
    (A.chart i).source ∩ (A.chart i) ⁻¹' S =
      (A.chart i).symm '' ((A.chart i).target ∩ S) := by
  ext x
  constructor
  · intro hx
    exact ⟨A.chart i x, ⟨(A.chart i).map_source hx.1, hx.2⟩, (A.chart i).left_inv hx.1⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(A.chart i).map_target hy.1, by simpa only [mem_preimage, (A.chart i).right_inv hy.1] using hy.2⟩

/-- Each coordinate preimage of an open target subset is open in the
chartwise topology. -/
theorem isOpen_chart_preimage (i : ι) (S : Set (H i)) (hS : IsOpen S) :
    @IsOpen X A.toTopologicalSpace ((A.chart i).source ∩ (A.chart i) ⁻¹' S) := by
  intro j
  let e := (A.chart j).symm.trans (A.chart i)
  have hEq : (A.chart j).target ∩ (A.chart j).symm ⁻¹' ((A.chart i).source ∩ (A.chart i) ⁻¹' S) =
      e.source ∩ e ⁻¹' S := by
    ext y
    change (y ∈ (A.chart j).target ∧ ((A.chart j).symm y ∈ (A.chart i).source ∧
      (A.chart i) ((A.chart j).symm y) ∈ S)) ↔
      ((y ∈ (A.chart j).target ∧ (A.chart j).symm y ∈ (A.chart i).source) ∧
      (A.chart i) ((A.chart j).symm y) ∈ S)
    exact and_assoc.symm
  rw [hEq]
  exact (A.continuous_overlap j i).isOpen_inter_preimage (A.open_overlap j i) hS

/-- The partial equivalences become genuine topology-compatible charts. -/
def openPartialHomeomorph (i : ι) :
    @OpenPartialHomeomorph X (H i) A.toTopologicalSpace (inferInstance) := by
  letI := A.toTopologicalSpace
  refine
    { toPartialEquiv := A.chart i
      open_source := A.isOpen_chart_source i
      open_target := A.open_target i
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }
  · exact continuousOn_iff'.mpr (fun S hS => ⟨(A.chart i).source ∩ (A.chart i) ⁻¹' S,
      A.isOpen_chart_preimage i S hS, by ext x; simp [and_comm, and_left_comm]⟩)
  · exact continuousOn_iff'.mpr (fun S hS => ⟨(A.chart i).target ∩ (A.chart i).symm ⁻¹' S,
      hS i, by ext x; simp [and_comm, and_left_comm]⟩)

/-- A map out of the glued space is continuous whenever it is continuous
in each chart, including the entire target of every local model. -/
theorem continuous_of_chartwise {Y : Type*} [TopologicalSpace Y] (f : X → Y)
    (hf : ∀ i, ContinuousOn (f ∘ (A.chart i).symm) (A.chart i).target) :
    @Continuous X Y A.toTopologicalSpace inferInstance f := by
  letI := A.toTopologicalSpace
  apply continuous_def.mpr
  intro S hS i
  exact (hf i).isOpen_inter_preimage (A.open_target i) hS

end CompatiblePartialAtlas

end

end Uniruledness.AbelianCover
