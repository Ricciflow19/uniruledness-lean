import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Uniruledness.AbelianCover.ComplexPolynomialComplement
import Uniruledness.AbelianCover.SimplyConnectedChartCover

/-!
# Surjectivity on fundamental groups after deleting a complex polynomial zero set
-/

namespace Uniruledness.AbelianCover

open Set Topology

noncomputable section

variable {ι : Type} [Fintype ι]

/-- The nonvanishing locus of a polynomial within a chosen coordinate open set. -/
def complexPolynomialNonvanishingWithin (p : MvPolynomial ι ℂ) (U : Set (ι → ℂ)) : Set U :=
  {x | MvPolynomial.aeval x.val p ≠ 0}

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem complexPolynomialNonvanishingWithin_has_local_chart (p : MvPolynomial ι ℂ)
    (hNZ : {z : ι → ℂ | MvPolynomial.aeval z p ≠ 0}.Nonempty)
    {U : Set (ι → ℂ)} (hU : IsOpen U) (x : U) :
    ∃ W : Set U, IsOpen W ∧ x ∈ W ∧ IsSimplyConnected W ∧
      IsPathConnected (complexPolynomialNonvanishingWithin p U ∩ W) := by
  obtain ⟨r, hr, hRU⟩ := Metric.eventually_nhds_iff_ball.mp (hU.eventually_mem x.property)
  let V := Metric.ball x.val r
  let W : Set U := (Subtype.val : U → ι → ℂ) ⁻¹' V
  have hSub : V ⊆ U := fun w hw => hRU w hw
  have hW : IsOpen W := Metric.isOpen_ball.preimage continuous_subtype_val
  have hx : x ∈ W := Metric.mem_ball_self hr
  let e : V → U := fun y => ⟨y.val, hSub y.property⟩
  have he : IsEmbedding e := IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _)
    continuous_subtype_val (by change IsEmbedding (Subtype.val : V → ι → ℂ); exact IsEmbedding.subtypeVal)
  have hRange : W = range e := by
    ext y
    constructor
    · intro hy
      exact ⟨⟨y.val, hy⟩, Subtype.ext rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.property
  have hSimply : IsSimplyConnected W := by
    letI : ContractibleSpace V := (convex_ball x.val r).contractibleSpace ⟨x.val, Metric.mem_ball_self hr⟩
    rw [hRange, ← image_univ]
    exact he.isSimplyConnected_image.mpr
      ((Homeomorph.Set.univ V).toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance)
  have hImage : (Subtype.val : U → ι → ℂ) '' (complexPolynomialNonvanishingWithin p U ∩ W) =
      {z : ι → ℂ | MvPolynomial.aeval z p ≠ 0} ∩ V := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hy
      exact ⟨e ⟨y, hy.2⟩, hy, rfl⟩
  refine ⟨W, hW, hx, hSimply, ?_⟩
  rw [IsInducing.subtypeVal.isPathConnected_iff, hImage]
  exact complexPolynomial_nonvanishing_inter_convex_isPathConnected p hNZ (convex_ball x.val r)
    Metric.isOpen_ball ⟨x.val, Metric.mem_ball_self hr⟩

set_option maxHeartbeats 10000000 in
/-- Deleting a complex polynomial zero set from an open coordinate
region induces a surjection on the fundamental group. -/
theorem complexPolynomialNonvanishingWithin_fundamentalGroup_surjective (p : MvPolynomial ι ℂ)
    (hNZ : {z : ι → ℂ | MvPolynomial.aeval z p ≠ 0}.Nonempty)
    {U : Set (ι → ℂ)} (hU : IsOpen U) (o : complexPolynomialNonvanishingWithin p U) :
    Function.Surjective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(complexPolynomialNonvanishingWithin p U, U)) o) := by
  letI : LocallyPathConnectedSpace (ι → ℂ) := LocallyPathConnectedSpace.of_bases
    (fun _ => Metric.nhds_basis_ball)
    (fun x r hr => (convex_ball x r).isPathConnected ⟨x, Metric.mem_ball_self hr⟩)
  letI : LocallyPathConnectedSpace U := hU.isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  have hD : Dense (complexPolynomialNonvanishingWithin p U) :=
    (complexPolynomial_nonvanishing_dense p hNZ).preimage hU.isOpenEmbedding_subtypeVal.isOpenMap
  choose W hOpen hMem hSimply hLocal using complexPolynomialNonvanishingWithin_has_local_chart p hNZ hU
  intro z
  obtain ⟨q, hq⟩ := pathQuotient_map_surjective_of_dense_chartCover _ hD W hOpen
    (fun x => ⟨x, hMem x⟩) hSimply hLocal (FundamentalGroup.toPath z)
  exact ⟨FundamentalGroup.fromPath q, congrArg FundamentalGroup.fromPath hq⟩

end

end Uniruledness.AbelianCover
