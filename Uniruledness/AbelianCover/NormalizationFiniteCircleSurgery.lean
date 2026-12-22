import Uniruledness.AbelianCover.NormalizationSurvivingCircleTubes
import Uniruledness.AbelianCover.CompactFundamentalGroupGenerators
import Uniruledness.AbelianCover.NormalizationRelativeSurgeryStep

/-! Surgery on a finite disjoint family of normally generating
circles produces a simply connected collared manifold. A compact
oriented initial manifold admits such a family. -/

namespace Uniruledness.AbelianCover

open Function Set TopologicalSpace Topology Path.Homotopic.Quotient
open scoped ContDiff Manifold

noncomputable section

private abbrev Model := 𝓡∂ 7
private abbrev Z := normalizationComplexPoints

variable {B : Type} [TopologicalSpace B]

/-- Interior circle surgeries with their retained smooth boundary
and the marking of the incoming normalization. -/
def NormalizationCircleSurgerySequence (C C' : CollaredNormalizationCircleState B) : Prop :=
  Relation.ReflTransGen (fun S T => Nonempty (NormalizationInteriorCircleSurgery S T)) C C'

private theorem simplyConnected_of_fundamentalGroup_eq_one
    {M : Type*} [TopologicalSpace M] [PathConnectedSpace M] (x : M)
    (h : ∀ k : FundamentalGroup M x, k = 1) : SimplyConnectedSpace M := by
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance, ?_⟩
  intro y p
  let D := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y x
  have hp : FundamentalGroup.fromPath (mk p) = (1 : FundamentalGroup M y) :=
    D.injective ((h _).trans (map_one D).symm)
  exact Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath hp)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 1500 in
/-- A finite disjoint family of framed circles whose transported
classes normally generate the fundamental group can all be surgered,
making the final manifold simply connected. -/
theorem exists_simplyConnected_after_disjoint_normalization_circle_surgeries_preserving_orientation
    [CompactSpace B] {ι : Type} [DecidableEq ι] (s : Finset ι) :
    ∀ (C : CollaredNormalizationCircleState B)
      (F : (↑s : Set ι) → FramedInteriorCircleTube Model C.carrier 6),
      Pairwise (fun i j => Disjoint (F i).tube.target (F j).tube.target) →
      Subgroup.normalClosure (range (fun i => C.circleClass (F i).core)) = ⊤ →
      ∃ C' : CollaredNormalizationCircleState B,
        NormalizationCircleSurgerySequence C C' ∧ SimplyConnectedSpace C'.carrier ∧
        (PositiveJacobianAtlas Model C.carrier → PositiveJacobianAtlas Model C'.carrier) := by
  induction s using Finset.induction_on with
  | empty =>
    intro C F _ hGen
    have hEmpty : range (fun i => C.circleClass (F i).core) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨i, rfl⟩
      exact Finset.notMem_empty i.val i.property
    have h : ∀ k : FundamentalGroup C.carrier C.point, k = 1 := by
      rw [hEmpty, Subgroup.normalClosure_empty] at hGen
      intro k
      exact Subgroup.mem_bot.mp (hGen.symm ▸ Subgroup.mem_top k)
    exact ⟨C, .refl, simplyConnected_of_fundamentalGroup_eq_one C.point h, id⟩
  | @insert a s ha ih =>
    intro C F hDisj hGen
    let a₀ : (↑(insert a s) : Set ι) := ⟨a, Finset.mem_insert_self a s⟩
    let e (i : (↑s : Set ι)) : (↑(insert a s) : Set ι) := ⟨i.val, Finset.mem_insert_of_mem i.property⟩
    have he : Injective e := fun _ _ h => Subtype.ext (congrArg (fun q : (↑(insert a s) : Set ι) => q.val) h)
    have hNe (i : (↑s : Set ι)) : a₀ ≠ e i := by
      intro hh
      have hh' : a = i.val := congrArg (fun q : (↑(insert a s) : Set ι) => q.val) hh
      exact ha (hh'.symm ▸ i.property)
    obtain ⟨C₁, D, L, hFrame, hL, hKill, hComp, hPos⟩ :=
      exists_normalization_interior_circle_surgery_preserving_orientation C (F a₀)
    obtain ⟨F₁, g, hDisj₁, hOld, hNew⟩ := D.exists_surviving_circle_tube_family (F ∘ e)
      (fun i => hFrame.symm ▸ hDisj (hNe i)) (fun _ _ hij => hDisj (he.ne hij))
    let N := Subgroup.normalClosure (range (fun i => C₁.circleClass (F₁ i).core))
    have hN : Subgroup.normalClosure (range (fun i => C.circleClass (F i).core)) ≤ N.comap L := by
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨i, rfl⟩
      rcases Finset.mem_insert.mp i.property with hi | hi
      · have hia : i = a₀ := Subtype.ext hi
        change L (C.circleClass (F i).core) ∈ N
        rw [hia, hKill]
        exact N.one_mem
      · let k : (↑s : Set ι) := ⟨i.val, hi⟩
        have hik : i = e k := Subtype.ext rfl
        change L (C.circleClass (F i).core) ∈ N
        rw [hik, show (F (e k)).core = D.originalInclusion.comp (g k) from hOld k]
        apply D.circleClass_mem_normal_of_retained L hComp (g k) N
        rw [← hNew k]
        exact Subgroup.subset_normalClosure (mem_range_self k)
    have hGen₁ : N = ⊤ := by
      rw [hGen] at hN
      apply top_unique
      intro b _
      obtain ⟨a, rfl⟩ := hL b
      exact hN (Subgroup.mem_top a)
    obtain ⟨C', hSeq, hSC, hPos'⟩ := ih C₁ F₁ hDisj₁ hGen₁
    exact ⟨C', hSeq.head ⟨D⟩, hSC, hPos' ∘ hPos⟩

/-- Surgery on a disjoint normally generating link produces a
simply connected collared manifold. -/
theorem exists_simplyConnected_after_disjoint_normalization_circle_surgeries
    [CompactSpace B] {ι : Type} [DecidableEq ι] (s : Finset ι) :
    ∀ (C : CollaredNormalizationCircleState B)
      (F : (↑s : Set ι) → FramedInteriorCircleTube Model C.carrier 6),
      Pairwise (fun i j => Disjoint (F i).tube.target (F j).tube.target) →
      Subgroup.normalClosure (range (fun i => C.circleClass (F i).core)) = ⊤ →
      ∃ C' : CollaredNormalizationCircleState B,
        NormalizationCircleSurgerySequence C C' ∧ SimplyConnectedSpace C'.carrier := by
  intro C F hDisj hGen
  obtain ⟨C', hSeq, hSC, _⟩ :=
    exists_simplyConnected_after_disjoint_normalization_circle_surgeries_preserving_orientation s C F hDisj hGen
  exact ⟨C', hSeq, hSC⟩

private theorem circleClass_mem_of_based_generator
    (C : CollaredNormalizationCircleState B) (f g : C(Circle, C.carrier)) (H : f.Homotopy g)
    (hf : f 1 = C.point) (N : Subgroup (FundamentalGroup C.carrier C.point)) [N.Normal]
    (hg : C.circleClass g ∈ N) :
    FundamentalGroup.mapOfEq f hf (FundamentalGroup.fromPath (mk fundamentalCircleLoop)) ∈ N := by
  let r := (Path.refl C.point).cast rfl hf
  have hs := (transportedLoop_mem_normal_iff N (PathConnectedSpace.somePath C.point (g 1))
    (r.trans (H.evalAt 1)) (fundamentalCircleLoop.map g.continuous)).mp hg
  rw [transportedLoop_eq_of_free_homotopy H 1 fundamentalCircleLoop r,
    transportedLoop_cast_refl hf] at hs
  rw [FundamentalGroup.mapOfEq_apply]
  change FundamentalGroup.fromPath ((Path.Homotopic.Quotient.map (mk fundamentalCircleLoop) f).cast hf.symm hf.symm) ∈ N
  rw [← mk_map, ← mk_cast]
  exact hs

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 1700 in
/-- A compact connected oriented collared normalization manifold
becomes simply connected by finitely many genuine interior
circle surgeries. The positive atlas extends at every stage. -/
theorem exists_oriented_normalization_circle_surgery_sequence_simplyConnected
    [CompactSpace B] (C : CollaredNormalizationCircleState B) (hOrient : PositiveJacobianAtlas Model C.carrier) :
    ∃ C' : CollaredNormalizationCircleState B,
      NormalizationCircleSurgerySequence C C' ∧ SimplyConnectedSpace C'.carrier ∧
      PositiveJacobianAtlas Model C'.carrier := by
  classical
  obtain ⟨s, hS⟩ := Group.isMulFG_iff.mp (compactManifold_fundamentalGroup_isMulFG Model C.point)
  let ι := (↑s : Set (FundamentalGroup C.carrier C.point))
  letI : TopologicalSpace ι := ⊥
  letI : DiscreteTopology ι := ⟨rfl⟩
  letI : IsManifold Model ∞ C.carrier := C.smooth
  choose f hf hF using fun i : ι => exists_circle_map_representing_fundamentalGroup C.point i.val
  obtain ⟨F, H, hDisj⟩ := exists_disjoint_framed_circle_tubes_of_oriented_collar (by decide : 1 < 6)
    Model hOrient C.boundaryRegion C.boundaryCollar C.boundary_subset C.positive_interior f
  let N := Subgroup.normalClosure (range (fun i => C.circleClass (F i).core))
  have hSub : (↑s : Set (FundamentalGroup C.carrier C.point)) ⊆ N := by
    intro a ha
    let i : ι := ⟨a, ha⟩
    have h := circleClass_mem_of_based_generator C (f i) (F i).core (H i).some (hf i) N
      (Subgroup.subset_normalClosure (mem_range_self i))
    change i.val ∈ N
    rwa [hF i] at h
  have hClosure : Subgroup.closure (↑s : Set (FundamentalGroup C.carrier C.point)) ≤ N :=
    (Subgroup.closure_le N).mpr hSub
  have hGen : N = ⊤ := top_unique (hS ▸ hClosure)
  obtain ⟨C', hSeq, hSC, hPos⟩ :=
    exists_simplyConnected_after_disjoint_normalization_circle_surgeries_preserving_orientation s C F hDisj hGen
  exact ⟨C', hSeq, hSC, hPos hOrient⟩

/-- Circle surgery makes an oriented collared normalization filling
simply connected. -/
theorem exists_normalization_circle_surgery_sequence_simplyConnected
    [CompactSpace B] (C : CollaredNormalizationCircleState B) (hOrient : PositiveJacobianAtlas Model C.carrier) :
    ∃ C' : CollaredNormalizationCircleState B,
      NormalizationCircleSurgerySequence C C' ∧ SimplyConnectedSpace C'.carrier := by
  obtain ⟨C', hSeq, hSC, _⟩ := exists_oriented_normalization_circle_surgery_sequence_simplyConnected C hOrient
  exact ⟨C', hSeq, hSC⟩

/-- At every stage of the circle surgeries the entire smooth
boundary is carried along with its marked incoming component. -/
theorem normalization_circle_surgery_sequence_boundary_diffeomorph
    {C C' : CollaredNormalizationCircleState B} (h : NormalizationCircleSurgerySequence C C') :
    letI := C.toCollaredNormalizationManifold.boundaryCharts
    letI := C'.toCollaredNormalizationManifold.boundaryCharts
    ∃ D : Model.boundary C.carrier ≃ₘ^∞⟮𝓘(ℝ, Fin 6 → ℝ), 𝓘(ℝ, Fin 6 → ℝ)⟯ Model.boundary C'.carrier,
      ∀ z : Z, D (C.toCollaredNormalizationManifold.incomingBoundary z) =
        C'.toCollaredNormalizationManifold.incomingBoundary z := by
  induction h with
  | refl =>
    letI := C.toCollaredNormalizationManifold.boundaryCharts
    exact ⟨Diffeomorph.refl _ _ _, fun _ => rfl⟩
  | @tail S T _ hLast ih =>
    letI := C.toCollaredNormalizationManifold.boundaryCharts
    letI := S.toCollaredNormalizationManifold.boundaryCharts
    letI := T.toCollaredNormalizationManifold.boundaryCharts
    obtain ⟨D, hD⟩ := ih
    obtain ⟨d⟩ := hLast
    exact ⟨D.trans d.boundary, fun z => by
      change d.boundary (D (C.toCollaredNormalizationManifold.incomingBoundary z)) = _
      rw [hD, d.incoming_eq]⟩

end

end Uniruledness.AbelianCover
