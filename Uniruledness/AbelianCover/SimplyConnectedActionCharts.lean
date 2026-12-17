import Uniruledness.AbelianCover.SimplyConnectedChartCover
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Homotopy.Product

/-! A continuous group action supplies local product charts wherever
the orbit map has a section. -/

namespace Uniruledness.AbelianCover

open Set Topology

noncomputable section

private theorem simplyConnectedSpace_prod (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y] : SimplyConnectedSpace (X × Y) := by
  apply (simply_connected_iff_unique_homotopic _).mpr
  refine ⟨inferInstance, ?_⟩
  intro x y
  obtain ⟨hX⟩ := (simply_connected_iff_unique_homotopic X).mp inferInstance |>.2 x.1 y.1
  obtain ⟨hY⟩ := (simply_connected_iff_unique_homotopic Y).mp inferInstance |>.2 x.2 y.2
  refine ⟨⟨⟨Path.Homotopic.prod hX.default hY.default⟩, ?_⟩⟩
  intro a
  change a = Path.Homotopic.prod hX.default hY.default
  rw [← Path.Homotopic.prod_projLeft_projRight a, hX.uniq (Path.Homotopic.projLeft a),
    hY.uniq (Path.Homotopic.projRight a)]

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- A section of the orbit map trivializes its preimage as a product
with the stabilizer. -/
def orbitPreimageHomeomorphStabilizer (x : X) (U : Set X) (s : C(U, G))
    (hs : ∀ u, s u • x = u.val) :
    {g : G // g • x ∈ U} ≃ₜ U × MulAction.stabilizer G x := by
  let p (g : {g : G // g • x ∈ U}) : U := ⟨g.val • x, g.property⟩
  have hp : Continuous p := (continuous_subtype_val.smul continuous_const).subtype_mk _
  let q (g : {g : G // g • x ∈ U}) : MulAction.stabilizer G x :=
    ⟨(s (p g))⁻¹ * g.val, by
      change ((s (p g))⁻¹ * g.val) • x = x
      rw [mul_smul, ← show (p g).val = g.val • x from rfl, ← hs, inv_smul_smul]⟩
  let r (v : U × MulAction.stabilizer G x) : {g : G // g • x ∈ U} :=
    ⟨s v.1 * v.2.val, by
      rw [mul_smul, show v.2.val • x = x from v.2.property, hs]
      exact v.1.property⟩
  refine
    { toFun := fun g => (p g, q g)
      invFun := r
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := hp.prodMk ?_
      continuous_invFun := ?_ }
  · intro g
    apply Subtype.ext
    change s (p g) * ((s (p g))⁻¹ * g.val) = g.val
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  · intro v
    have hFirst : p (r v) = v.1 := by
      apply Subtype.ext
      change (s v.1 * v.2.val) • x = v.1.val
      rw [mul_smul, show v.2.val • x = x from v.2.property, hs]
    refine Prod.ext hFirst (Subtype.ext ?_)
    change (s (p (r v)))⁻¹ * (s v.1 * v.2.val) = v.2.val
    rw [hFirst, ← mul_assoc, inv_mul_cancel, one_mul]
  · exact ((s.continuous.comp hp).inv.mul continuous_subtype_val).subtype_mk _
  · exact ((s.continuous.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _

/-- Simply connected orbit charts with path connected overlaps and a
simply connected stabilizer give a simply connected acting group. -/
theorem simplyConnectedSpace_of_orbitChartCover {ι : Type*} (x : X) (U : ι → Set X)
    (hOpen : ∀ i, IsOpen (U i)) (hCover : ∀ y : X, ∃ i, y ∈ U i)
    (hCharts : ∀ i, IsSimplyConnected (U i)) (hOverlap : ∀ i j, IsPathConnected (U i ∩ U j))
    (o : X) (ho : ∀ i, o ∈ U i)
    (s : ∀ i, C(U i, G)) (hs : ∀ i u, s i u • x = u.val)
    [SimplyConnectedSpace (MulAction.stabilizer G x)] : SimplyConnectedSpace G := by
  classical
  let V (i : ι) := (fun g : G => g • x) ⁻¹' U i
  have hV (i : ι) : IsSimplyConnected (V i) := by
    let : SimplyConnectedSpace (U i) := hCharts i
    let : SimplyConnectedSpace (U i × MulAction.stabilizer G x) := simplyConnectedSpace_prod _ _
    exact (orbitPreimageHomeomorphStabilizer x (U i) (s i) (hs i)).toHomotopyEquiv.simplyConnectedSpace_iff.mpr
      inferInstance
  obtain ⟨i₀, hi₀⟩ := hCover o
  let z := s i₀ ⟨o, hi₀⟩
  have hz : z • x = o := hs i₀ ⟨o, hi₀⟩
  refine simplyConnectedSpace_of_commonPoint_chartCover V
    (fun i => (hOpen i).preimage (continuous_id.smul continuous_const))
    (fun g => hCover (g • x)) hV ?_ z (fun i => by
      change z • x ∈ U i
      rw [hz]
      exact ho i)
  intro i j
  let sij : C(↥(U i ∩ U j), G) := (s i).comp ⟨fun y => ⟨y.val, y.property.1⟩,
    continuous_subtype_val.subtype_mk _⟩
  have hsij (y : ↥(U i ∩ U j)) : sij y • x = y.val := hs i ⟨y.val, y.property.1⟩
  let : PathConnectedSpace ↥(U i ∩ U j) := (isPathConnected_iff_pathConnectedSpace.mp (hOverlap i j))
  exact isPathConnected_iff_pathConnectedSpace.mpr
    ((orbitPreimageHomeomorphStabilizer x (U i ∩ U j) sij hsij).symm.surjective.pathConnectedSpace
      (orbitPreimageHomeomorphStabilizer x (U i ∩ U j) sij hsij).symm.continuous)

end

end Uniruledness.AbelianCover
