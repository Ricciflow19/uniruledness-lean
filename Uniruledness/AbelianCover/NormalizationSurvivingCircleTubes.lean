import Uniruledness.AbelianCover.NormalizationCircleSurgery

/-! A disjoint tube is carried through the retained region. Its
fundamental-group class is carried by the surgery quotient, up
to the reference paths used to close the loop. -/

namespace Uniruledness.AbelianCover

open Function Metric Set TopologicalSpace Topology
open scoped Manifold

noncomputable section

private abbrev Model := 𝓡∂ 7

variable {B : Type} [TopologicalSpace B] {C C' : CollaredNormalizationCircleState B}

namespace NormalizationInteriorCircleSurgery

/-- A tube disjoint from the surgery tube lies in the retained part. -/
theorem tube_target_subset_retained (D : NormalizationInteriorCircleSurgery C C')
    (T : FramedInteriorCircleTube Model C.carrier 6)
    (h : Disjoint D.frame.tube.target T.tube.target) : T.tube.target ⊆ D.retained := by
  intro x hx
  change D.a < D.radial x
  by_contra! hrad
  have hx' : x ∈ D.radial ⁻¹' Iio D.b := hrad.trans_lt D.hab
  rw [D.below_cap] at hx'
  obtain ⟨p, hp, rfl⟩ := hx'
  have hp' : p ∈ D.frame.tube.source := D.frame.tube_source.symm ▸ ⟨hp.1, ball_subset_ball D.hbr.le hp.2⟩
  exact Set.disjoint_left.mp h (D.frame.tube.map_source hp') hx

/-- For a circle in the retained part, compatibility of the
surgery homomorphism on that part carries any normal-closure test
on its new core to the original class. -/
theorem circleClass_mem_normal_of_retained (D : NormalizationInteriorCircleSurgery C C')
    (L : FundamentalGroup C.carrier C.point →* FundamentalGroup C'.carrier C'.point)
    (hL : L.comp (FundamentalGroup.map D.originalInclusion ⟨C.point, D.point_retained⟩) =
      FundamentalGroup.mapOfEq D.newInclusion D.point_eq)
    (g : C(Circle, D.retained)) (N : Subgroup (FundamentalGroup C'.carrier C'.point)) [N.Normal]
    (hg : C'.circleClass (D.newInclusion.comp g) ∈ N) :
    L (C.circleClass (D.originalInclusion.comp g)) ∈ N := by
  letI : PathConnectedSpace D.retained := D.retained_connected
  let x : D.retained := ⟨C.point, D.point_retained⟩
  let s := PathConnectedSpace.somePath x (g 1)
  let k := fundamentalCircleLoop.map g.continuous
  let i := D.originalInclusion
  let j := D.newInclusion
  let r := PathConnectedSpace.somePath C.point ((i.comp g) 1)
  let t := PathConnectedSpace.somePath C'.point ((j.comp g) 1)
  change transportedLoop t (fundamentalCircleLoop.map (j.comp g).continuous) ∈ N at hg
  have hj : j x = C'.point := D.point_eq
  let s' := (s.map j.continuous).cast hj.symm rfl
  have hJ₀ : transportedLoop s' (k.map j.continuous) ∈ N := by
    have h := (transportedLoop_mem_normal_iff N t s' (fundamentalCircleLoop.map (j.comp g).continuous)).mp hg
    have hp : k.map j.continuous = fundamentalCircleLoop.map (j.comp g).continuous :=
      Path.map_map fundamentalCircleLoop g.continuous j.continuous
    exact (congrArg (transportedLoop s') hp).symm ▸ h
  have hJ : FundamentalGroup.mapOfEq j hj (transportedLoop s k) ∈ N :=
    (fundamentalGroup_mapOfEq_transportedLoop j hj s k).symm ▸ hJ₀
  have hI : transportedLoop (s.map i.continuous) (fundamentalCircleLoop.map (i.comp g).continuous) ∈ N.comap L := by
    have hp : k.map i.continuous = fundamentalCircleLoop.map (i.comp g).continuous :=
      Path.map_map fundamentalCircleLoop g.continuous i.continuous
    have hMap : L (transportedLoop (s.map i.continuous) (k.map i.continuous)) =
        FundamentalGroup.mapOfEq j hj (transportedLoop s k) :=
      (congrArg L (fundamentalGroup_map_transportedLoop i s k).symm).trans
        (DFunLike.congr_fun hL (transportedLoop s k))
    have hMapN : L (transportedLoop (s.map i.continuous) (k.map i.continuous)) ∈ N := hMap.symm ▸ hJ
    exact (congrArg (transportedLoop (s.map i.continuous)) hp) ▸
      (show transportedLoop (s.map i.continuous) (k.map i.continuous) ∈ N.comap L from hMapN)
  exact (transportedLoop_mem_normal_iff (N.comap L) _ r _).mp hI

/-- A disjoint family persists as a disjoint family, with the
old and new circle maps factored through the same retained cores. -/
theorem exists_surviving_circle_tube_family {ι : Type}
    (D : NormalizationInteriorCircleSurgery C C')
    (T : ι → FramedInteriorCircleTube Model C.carrier 6)
    (hT : ∀ i, Disjoint D.frame.tube.target (T i).tube.target)
    (hDisj : Pairwise (fun i j => Disjoint (T i).tube.target (T j).tube.target)) :
    ∃ (T' : ι → FramedInteriorCircleTube Model C'.carrier 6) (g : ι → C(Circle, D.retained)),
      Pairwise (fun i j => Disjoint (T' i).tube.target (T' j).tube.target) ∧
      (∀ i, (T i).core = D.originalInclusion.comp (g i)) ∧
      ∀ i, (T' i).core = D.newInclusion.comp (g i) := by
  let j := D.newInclusion
  have hEmb : IsOpenEmbedding j :=
    D.identify.isOpenEmbedding.comp (openOverlapGlueInl_isOpenEmbedding D.overlap)
  have hRetain (i : ι) := D.tube_target_subset_retained (T i) (hT i)
  have hCore (i : ι) (z : Circle) : (T i).core z ∈ D.retained := by
    apply hRetain i
    rw [← (T i).tube_core]
    exact (T i).tube.map_source ((T i).tube_source.symm ▸ ⟨mem_univ _, mem_ball_self (T i).radius_pos⟩)
  let g (i : ι) : C(Circle, D.retained) :=
    ⟨fun z => ⟨(T i).core z, hCore i z⟩, (T i).core.continuous.subtype_mk _⟩
  choose T' hTarget hNew using fun i =>
    exists_transferred_framed_interior_circle_tube (T i) D.retained (hRetain i) j D.retained_smooth hEmb
  refine ⟨T', g, ?_, fun i => ContinuousMap.ext (fun _ => rfl), ?_⟩
  · intro i k hik
    rw [hTarget, hTarget]
    refine Set.disjoint_left.mpr ?_
    rintro y ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
    exact Set.disjoint_left.mp (hDisj hik) hx
      (show x.val ∈ (T k).tube.target from hEmb.injective he ▸ hx')
  · intro i
    apply ContinuousMap.ext
    intro z
    obtain ⟨x, hx, he⟩ := hNew i z
    exact he.trans (congrArg j (Subtype.ext hx))

end NormalizationInteriorCircleSurgery

end

end Uniruledness.AbelianCover
