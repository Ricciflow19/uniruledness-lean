import Uniruledness.AbelianCover.FiniteSecondHomotopyFromCompactLifts
import Uniruledness.AbelianCover.BoundaryCollarPushIntoInterior
import Uniruledness.AbelianCover.InteriorNearestPointRetraction
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-! Finite generation of the second homotopy group for simply
connected compact manifolds with a full boundary collar. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped Topology.Homotopy unitInterval ContDiff Manifold

noncomputable section

private abbrev Square := Fin 2 → I

variable {M : Type*} [TopologicalSpace M]

/-- A homotopy from the identity induces a bijection on the second
homotopy group, with the basepoint sent along the homotopy. -/
theorem secondHomotopy_induced_bijective_of_id_homotopy [SimplyConnectedSpace M]
    {g : C(M, M)} (F : (ContinuousMap.id M).Homotopy g) (x : M) :
    Bijective (homotopyGroupInducedMap (N := Fin 2) (x := x) g (rfl : g x = g x)) := by
  let trace (y : M) : Path y (g y) :=
    { toFun := fun t => F (t, y)
      continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_const)
      source' := F.apply_zero y
      target' := F.apply_one y }
  have hTrace (y : M) (p : GenLoop (Fin 2) M y) :
      p.val.HomotopicRel (squareRebase (postcomposeGenLoop g rfl p) (trace y)).val (Cube.boundary (Fin 2)) := by
    let H : p.val.Homotopy (postcomposeGenLoop g rfl p).val :=
      { toFun := fun z => F (z.1, p z.2)
        continuous_toFun := F.continuous.comp (continuous_fst.prodMk (p.val.continuous.comp continuous_snd))
        map_zero_left := fun z => F.apply_zero (p z)
        map_one_left := fun z => F.apply_one (p z) }
    apply squareRebase_homotopicRel_of_boundary_sweep p _ (trace y) H
    intro t z hz
    change F (t, p z) = F (t, y)
    rw [GenLoop.boundary p z hz]
  let G := homotopyGroupInducedMap (N := Fin 2) (x := x) g (rfl : g x = g x)
  change Bijective G
  refine ⟨(injective_iff_map_eq_one G).mpr ?_, ?_⟩
  · intro a ha
    obtain ⟨p, rfl⟩ := Quotient.exists_rep a
    have he : (Quotient.mk'' (postcomposeGenLoop g rfl p) : HomotopyGroup (Fin 2) M (g x)) =
        Quotient.mk'' GenLoop.const := by
      exact ha.trans HomotopyGroup.one_def
    obtain ⟨He⟩ := Quotient.exact he
    have hRebase := squareRebase_homotopicRel_of_homotopies He (Path.Homotopy.refl (trace x))
    exact (Quotient.sound ((hTrace x p).trans (hRebase.trans (squareRebase_const_homotopicRel (trace x)))) :
      (Quotient.mk'' p : HomotopyGroup (Fin 2) M x) = Quotient.mk'' GenLoop.const).trans HomotopyGroup.one_def.symm
  · intro a
    obtain ⟨p, rfl⟩ := Quotient.exists_rep a
    refine ⟨Quotient.mk'' (squareRebase p (trace x)), ?_⟩
    change (Quotient.mk'' (postcomposeGenLoop g rfl (squareRebase p (trace x))) : HomotopyGroup (Fin 2) M (g x)) = _
    rw [postcomposeGenLoop_squareRebase]
    obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic ((trace x).map g.continuous) (trace (g x))
    exact Quotient.sound ((squareRebase_homotopicRel_of_path_homotopy _ H).trans (hTrace (g x) p).symm)

set_option maxHeartbeats 5500000 in
/-- A simply connected compact smooth manifold with a compact full
boundary collar has a finitely generated second homotopy group at
every basepoint. -/
theorem secondHomotopy_fg_of_compact_full_boundary_collar
    {D H B : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
    [TopologicalSpace H] [ChartedSpace H M]
    (J : ModelWithCorners ℝ D H) [IsManifold J ∞ M]
    [CompactSpace M] [T2Space M] [SimplyConnectedSpace M]
    [TopologicalSpace B] [CompactSpace B]
    (U : TopologicalSpace.Opens M) (e : (B × Set.Ico (0 : ℝ) 1) ≃ₜ U)
    (hBoundary : J.boundary M ⊆ U)
    (hPositive : ∀ b t, 0 < t.val → (e (b, t)).val ∈ J.interior M)
    (x : M) :
    Group.FG (HomotopyGroup (Fin 2) M x) := by
  have hBdy : (J.interior M)ᶜ ⊆ U := (J.compl_interior (M := M)) ▸ hBoundary
  obtain ⟨g, F, hg, hFixed⟩ :=
    exists_homotopy_push_full_boundary_collar_fixed_on_image (J.interior M) U e hBdy hPositive
  let y := g x
  letI : Nonempty (manifoldInteriorOpen J (M := M)) := ⟨⟨y, hg x⟩⟩
  letI : ChartedSpace D (manifoldInteriorOpen J (M := M)) := boundarylessInteriorChartedSpace J
  obtain ⟨k, j, hj, hEmb, hImm⟩ := exists_embedding_euclidean_of_compact («I» := J) (M := M)
  let E := EuclideanSpace ℝ (Fin k)
  let j' : C(M, E) := ⟨j, hj.continuous⟩
  obtain ⟨V, hV, hImage, hrSmooth, _⟩ :=
    interiorNearestPoint_smooth_submersion_on_neighborhood J j' hj hEmb.injective hImm
  let r : E → M := Subtype.val ∘ interiorNearestPoint J j'
  have hr : ContinuousOn r V := continuous_subtype_val.comp_continuousOn hrSmooth.continuousOn
  have hrRet (p : M) (hp : p ∈ J.interior M) : r (j' p) = p :=
    congrArg Subtype.val (interiorNearestPoint_leftInverse J j' hEmb.injective ⟨p, hp⟩)
  let w := j' y
  have hrw : r w = y := hrRet y (hg x)
  let K := range (j'.comp g)
  have hK : IsCompact K := isCompact_range (j'.comp g).continuous
  have hw : w ∈ K := mem_range_self x
  have hKU : K ⊆ V := by
    rintro _ ⟨p, rfl⟩
    exact hImage (mem_range_self (⟨g p, hg p⟩ : manifoldInteriorOpen J (M := M)))
  have hFG : Group.FG (HomotopyGroup (Fin 2) M (r w)) := by
    apply secondHomotopy_fg_of_compact_retracted_lifts hV hK hKU r hr hw
    intro p
    let f : C(Square, E) := j'.comp (g.comp p.val)
    have hf : range f ⊆ K := fun _ ⟨z, hz⟩ => hz ▸ mem_range_self (p z)
    have hgy : g y = y := (F.apply_one y).symm.trans (hFixed 1 x)
    have hb (z : Square) (hz : z ∈ Cube.boundary (Fin 2)) : f z = w := by
      change j' (g (p z)) = j' y
      rw [GenLoop.boundary p z hz, hrw, hgy]
    refine ⟨f, hf, hb, ⟨{ toFun := fun z => F (z.1, p z.2)
                          continuous_toFun := F.continuous.comp (continuous_fst.prodMk (p.val.continuous.comp continuous_snd))
                          map_zero_left := fun z => F.apply_zero (p z)
                          map_one_left := ?_
                          prop' := ?_ }⟩⟩
    · intro z
      change F (1, p z) = r (j' (g (p z)))
      exact (F.apply_one (p z)).trans (hrRet _ (hg (p z))).symm
    · intro t z hz
      change F (t, p z) = p z
      rw [GenLoop.boundary p z hz, hrw]
      exact hFixed t x
  letI : Group.FG (HomotopyGroup (Fin 2) M (g x)) := by
    change Group.FG (HomotopyGroup (Fin 2) M y)
    rwa [← hrw]
  let G := MulEquiv.ofBijective (homotopyGroupInducedMap (N := Fin 2) (x := x) g (rfl : g x = g x))
    (secondHomotopy_induced_bijective_of_id_homotopy F x)
  exact Group.fg_of_surjective (f := G.symm.toMonoidHom) G.symm.surjective

end

end Uniruledness.AbelianCover
