import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Homotopy.Product
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Fundamental group coordinates for homeomorphisms and products
-/

namespace Uniruledness.AbelianCover

open Path.Homotopic.Quotient

noncomputable section

private theorem fundamentalGroup_exists_basedPath {X : Type*} [TopologicalSpace X] {x : X}
    (a : FundamentalGroup X x) : ∃ p : Path x x, a = FundamentalGroup.fromPath (mk p) := by
  obtain ⟨p, hp⟩ := Quotient.exists_rep (FundamentalGroup.toPath a)
  change mk p = FundamentalGroup.toPath a at hp
  exact ⟨p, (congrArg (fun q : Path.Homotopic.Quotient x x => FundamentalGroup.fromPath q) hp).symm⟩

/-- Fundamental group maps compose as the underlying continuous maps do. -/
theorem fundamentalGroup_map_comp'
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (x : X) :
    FundamentalGroup.map (g.comp f) x =
      (FundamentalGroup.map g (f x)).comp (FundamentalGroup.map f x) := by
  apply MonoidHom.ext
  intro a
  obtain ⟨p, hp⟩ := Quotient.exists_rep (FundamentalGroup.toPath a)
  have ha : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = a :=
    congrArg FundamentalGroup.fromPath hp
  rw [← ha]
  rfl

/-- A homeomorphism induces an isomorphism of fundamental groups at
the corresponding basepoints. -/
def fundamentalGroupHomeomorphEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : FundamentalGroup X x ≃* FundamentalGroup Y (e x) := by
  let E : C(X, Y) := ⟨e, e.continuous⟩
  let F : C(Y, X) := ⟨e.symm, e.symm.continuous⟩
  apply MulEquiv.ofBijective (FundamentalGroup.map E x)
  constructor
  · intro a b h
    obtain ⟨p, rfl⟩ := fundamentalGroup_exists_basedPath a
    obtain ⟨q, rfl⟩ := fundamentalGroup_exists_basedPath b
    change FundamentalGroup.fromPath (mk p) = FundamentalGroup.fromPath (mk q)
    apply congrArg FundamentalGroup.fromPath
    apply eq.mpr
    have hP : mk (p.map E.continuous) = mk (q.map E.continuous) := congrArg FundamentalGroup.toPath h
    obtain ⟨H⟩ := (eq.mp hP).map F
    let hX : x = F (E x) := (e.symm_apply_apply x).symm
    have hp : ((p.map E.continuous).map F.continuous).cast hX hX = p := by
      ext t
      exact e.symm_apply_apply (p t)
    have hq : ((q.map E.continuous).map F.continuous).cast hX hX = q := by
      ext t
      exact e.symm_apply_apply (q t)
    exact ⟨(H.pathCast hX hX).cast hp hq⟩
  · intro a
    obtain ⟨p, rfl⟩ := fundamentalGroup_exists_basedPath a
    let hX : x = F (E x) := (e.symm_apply_apply x).symm
    let q : Path x x := (p.map F.continuous).cast hX hX
    refine ⟨FundamentalGroup.fromPath (mk q), ?_⟩
    change FundamentalGroup.fromPath (mk (q.map E.continuous)) = FundamentalGroup.fromPath (mk p)
    have h : q.map E.continuous = p := by ext t; exact e.apply_symm_apply (p t)
    rw [h]

/-- A homotopy equivalence induces a bijection of fundamental groups
at corresponding basepoints. -/
theorem fundamentalGroup_map_bijective_of_homotopyEquiv
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (D : ContinuousMap.HomotopyEquiv X Y) (x : X) : Function.Bijective (FundamentalGroup.map D.toFun x) := by
  let F := FundamentalGroupoidFunctor.equivOfHomotopyEquiv D
  have hF := F.fullyFaithfulFunctor.map_bijective (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk x)
  constructor
  · intro a b hab
    exact congrArg FundamentalGroup.fromArrow (hF.injective (congrArg FundamentalGroup.toArrow hab))
  · intro b
    obtain ⟨a, ha⟩ := hF.surjective b.toArrow
    exact ⟨FundamentalGroup.fromArrow a, congrArg FundamentalGroup.fromArrow ha⟩


/-- The fundamental group of a product is the product of the two
fundamental groups, via the coordinate projections. -/
def fundamentalGroupProdEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) : FundamentalGroup (X × Y) (x, y) ≃*
      FundamentalGroup X x × FundamentalGroup Y y := by
  let unprod := (FundamentalGroup.map (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X)) (x, y)).prod
    (FundamentalGroup.map (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y)) (x, y))
  apply MulEquiv.ofBijective unprod
  constructor
  · intro a b h
    have hp : Path.Homotopic.projLeft (FundamentalGroup.toPath a) =
        Path.Homotopic.projLeft (FundamentalGroup.toPath b) := congrArg (fun p => FundamentalGroup.toPath p.1) h
    have hq : Path.Homotopic.projRight (FundamentalGroup.toPath a) =
        Path.Homotopic.projRight (FundamentalGroup.toPath b) := congrArg (fun p => FundamentalGroup.toPath p.2) h
    have hP := congrArg₂ Path.Homotopic.prod hp hq
    rw [Path.Homotopic.prod_projLeft_projRight, Path.Homotopic.prod_projLeft_projRight] at hP
    exact congrArg FundamentalGroup.fromPath hP
  · rintro ⟨a, b⟩
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.prod (FundamentalGroup.toPath a) (FundamentalGroup.toPath b)),
      Prod.ext ?_ ?_⟩
    · exact congrArg FundamentalGroup.fromPath (Path.Homotopic.projLeft_prod _ _)
    · exact congrArg FundamentalGroup.fromPath (Path.Homotopic.projRight_prod _ _)

/-- The fundamental group of a dependent product is computed
coordinatewise. -/
def fundamentalGroupPiEquiv {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (x : ∀ i, X i) : FundamentalGroup (∀ i, X i) x ≃* (∀ i, FundamentalGroup (X i) (x i)) := by
  let coordinate (i : ι) := FundamentalGroup.map (⟨fun y => y i, continuous_apply i⟩ : C((∀ i, X i), X i)) x
  let proj : FundamentalGroup (∀ i, X i) x →* (∀ i, FundamentalGroup (X i) (x i)) :=
    { toFun := fun p i => coordinate i p
      map_one' := funext fun i => map_one (coordinate i)
      map_mul' := fun p q => funext fun i => map_mul (coordinate i) p q }
  apply MulEquiv.ofBijective proj
  constructor
  · intro a b h
    have hP (i : ι) : Path.Homotopic.proj i (FundamentalGroup.toPath a) =
        Path.Homotopic.proj i (FundamentalGroup.toPath b) :=
      congrArg (fun p => FundamentalGroup.toPath (p i)) h
    have hQ := congrArg Path.Homotopic.pi (funext hP)
    rw [Path.Homotopic.pi_proj, Path.Homotopic.pi_proj] at hQ
    exact congrArg FundamentalGroup.fromPath hQ
  · intro q
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.pi (fun i => FundamentalGroup.toPath (q i))), funext ?_⟩
    intro i
    exact congrArg FundamentalGroup.fromPath (Path.Homotopic.proj_pi i _)

end

end Uniruledness.AbelianCover
