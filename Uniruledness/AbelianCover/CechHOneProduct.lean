import Mathlib.LinearAlgebra.Quotient.Pi
import Uniruledness.AbelianCover.CechResidueHOneComparison

/-!
# First Čech cohomology of a finite product of cochain complexes
-/

namespace Uniruledness.AbelianCover

universe u

noncomputable section

variable {R : Type*} [CommRing R]
variable {A₀ A₁ A₂ : Type*}
variable [AddCommGroup A₀] [Module R A₀] [AddCommGroup A₁] [Module R A₁]
variable [AddCommGroup A₂] [Module R A₂]

/-- First cohomology presented as the module of cocycles modulo coboundaries. -/
abbrev CechHOne (d₀ : A₀ →ₗ[R] A₁) (d₁ : A₁ →ₗ[R] A₂) (h : ∀ x, d₁ (d₀ x) = 0) :=
  (↥d₁.ker ⧸ (cechOneBoundaries d₀ d₁ h).range)

section

variable {ι : Type*} {X Y : ι → Type*}
variable [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Module R (Y i)]

/-- Apply a family of linear maps in each factor of the product. -/
def cechPiMap (d : ∀ i, X i →ₗ[R] Y i) : (∀ i, X i) →ₗ[R] (∀ i, Y i) :=
  LinearMap.pi (fun i => (d i).comp (LinearMap.proj i))

@[simp]
theorem cechPiMap_apply (d : ∀ i, X i →ₗ[R] Y i) (x : ∀ i, X i) (i : ι) :
    cechPiMap d x i = d i (x i) :=
  rfl

/-- Product cocycles are exactly tuples of cocycles. -/
def cechPiCyclesEquiv (d : ∀ i, X i →ₗ[R] Y i) :
    (cechPiMap d).ker ≃ₗ[R] (∀ i, (d i).ker) where
  toFun x i := ⟨x.val i, congrFun (LinearMap.mem_ker.mp x.property) i⟩
  invFun x := ⟨fun i => (x i).val, funext fun i => LinearMap.mem_ker.mp (x i).property⟩
  left_inv x := Subtype.ext rfl
  right_inv x := funext fun i => Subtype.ext rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end

variable {ι : Type*} {X₀ X₁ X₂ : ι → Type*}
variable [∀ i, AddCommGroup (X₀ i)] [∀ i, Module R (X₀ i)]
variable [∀ i, AddCommGroup (X₁ i)] [∀ i, Module R (X₁ i)]
variable [∀ i, AddCommGroup (X₂ i)] [∀ i, Module R (X₂ i)]

theorem cechPiMap_comp_zero (d₀ : ∀ i, X₀ i →ₗ[R] X₁ i) (d₁ : ∀ i, X₁ i →ₗ[R] X₂ i)
    (h : ∀ i x, d₁ i (d₀ i x) = 0) (x : ∀ i, X₀ i) :
    cechPiMap d₁ (cechPiMap d₀ x) = 0 :=
  funext fun i => h i (x i)

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first cohomology of the product complex is the product of the
first cohomology modules of its factors. -/
def cechPiHOneEquiv [Fintype ι] [DecidableEq ι]
    (d₀ : ∀ i, X₀ i →ₗ[R] X₁ i) (d₁ : ∀ i, X₁ i →ₗ[R] X₂ i)
    (h : ∀ i x, d₁ i (d₀ i x) = 0) :
    CechHOne (cechPiMap d₀) (cechPiMap d₁) (cechPiMap_comp_zero d₀ d₁ h) ≃ₗ[R]
      (∀ i, CechHOne (d₀ i) (d₁ i) (h i)) := by
  let E := cechPiCyclesEquiv d₁
  let p := (cechOneBoundaries (cechPiMap d₀) (cechPiMap d₁) (cechPiMap_comp_zero d₀ d₁ h)).range
  let q (i : ι) := (cechOneBoundaries (d₀ i) (d₁ i) (h i)).range
  have hBoundary : p.map E.toLinearMap = Submodule.pi Set.univ q := by
    ext y
    constructor
    · rintro ⟨x, ⟨v, rfl⟩, rfl⟩ i _
      exact ⟨v i, Subtype.ext rfl⟩
    · intro hy
      have hv (i : ι) : ∃ v, cechOneBoundaries (d₀ i) (d₁ i) (h i) v = y i :=
        hy i (Set.mem_univ i)
      choose v hv using hv
      refine ⟨_, ⟨v, rfl⟩, funext fun i => Subtype.ext ?_⟩
      exact congrArg Subtype.val (hv i)
  exact (Submodule.Quotient.equiv p (Submodule.pi Set.univ q) E hBoundary).trans (Submodule.quotientPi q)

end

end Uniruledness.AbelianCover
