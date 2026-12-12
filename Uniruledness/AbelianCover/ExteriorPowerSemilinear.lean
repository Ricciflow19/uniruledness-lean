import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# Exterior powers of semilinear maps
-/

namespace Uniruledness.AbelianCover

open Function

noncomputable section

variable {R S T M N P : Type*} [CommRing R] [CommRing S] [CommRing T]
variable [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
variable [Module R M] [Module S N] [Module T P]

variable {σ : R →+* S} {τ : S →+* T}

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A semilinear map induces the same change of scalars on exterior powers. -/
def exteriorPowerSemilinearMap (n : ℕ) (f : M →ₛₗ[σ] N) :
    (⋀[R]^n M) →ₛₗ[σ] (⋀[S]^n N) := by
  let W := ⋀[S]^n N
  letI : Module R W := Module.compHom W σ
  let v := exteriorPower.ιMulti S n (M := N)
  have hUpdate [dec : DecidableEq (Fin n)] (x : Fin n → M) (i : Fin n) (a : M) :
      (fun j => f (update x i a j)) = update (fun j => f (x j)) i (f a) := by
    funext j
    by_cases h : j = i
    · subst j
      simp only [update_self]
    · simp only [update_of_ne h]
  let a : M [⋀^Fin n]→ₗ[R] W :=
    { toFun := fun x => v (f ∘ x)
      map_update_add' := by
        intro dec x i p q
        change v (fun j => f (update x i (p + q) j)) =
          v (fun j => f (update x i p j)) + v (fun j => f (update x i q j))
        let y := fun j => f (x j)
        calc
          _ = v (update y i (f (p + q))) := congrArg v (hUpdate (dec := dec) x i (p + q))
          _ = v (update y i (f p)) + v (update y i (f q)) := by rw [map_add, v.map_update_add]
          _ = _ := congrArg₂ (· + ·) (congrArg v (hUpdate (dec := dec) x i p).symm)
            (congrArg v (hUpdate (dec := dec) x i q).symm)
      map_update_smul' := by
        intro dec x i r p
        change v (fun j => f (update x i (r • p) j)) =
          σ r • v (fun j => f (update x i p j))
        let y := fun j => f (x j)
        calc
          _ = v (update y i (f (r • p))) := congrArg v (hUpdate (dec := dec) x i (r • p))
          _ = σ r • v (update y i (f p)) := by rw [map_smulₛₗ, v.map_update_smul]
          _ = _ := congrArg (fun z => σ r • v z) (hUpdate (dec := dec) x i p).symm
      map_eq_zero_of_eq' := fun x i j h hne => v.map_eq_zero_of_eq (f ∘ x) (congrArg f h) hne }
  let g := exteriorPower.alternatingMapLinearEquiv a
  exact
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun r p => g.map_smul r p }

@[simp]
theorem exteriorPowerSemilinearMap_wedge (n : ℕ) (f : M →ₛₗ[σ] N) (x : Fin n → M) :
    exteriorPowerSemilinearMap n f (exteriorPower.ιMulti R n x) =
      exteriorPower.ιMulti S n (f ∘ x) := by
  letI : Module R (⋀[S]^n N) := Module.compHom _ σ
  unfold exteriorPowerSemilinearMap
  exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

/-- A semilinear map between exterior powers is determined by its
values on the decomposable wedges. -/
theorem exteriorPowerSemilinearMap_ext (n : ℕ)
    {f g : (⋀[R]^n M) →ₛₗ[σ] (⋀[S]^n N)}
    (h : ∀ x : Fin n → M, f (exteriorPower.ιMulti R n x) = g (exteriorPower.ιMulti R n x)) :
    f = g := by
  apply LinearMap.ext
  intro x
  have hx : x ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R n (M := M))) := by
    rw [exteriorPower.ιMulti_span]
    exact Submodule.mem_top
  refine Submodule.span_induction (p := fun x _ => f x = g x) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨x, rfl⟩
    exact h x
  · simp only [map_zero]
  · intro x y _ _ hx hy
    simp only [map_add, hx, hy]
  · intro r x _ hx
    simp only [map_smulₛₗ, hx]

@[simp]
theorem exteriorPowerSemilinearMap_id (n : ℕ) :
    exteriorPowerSemilinearMap n (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  apply exteriorPowerSemilinearMap_ext
  intro x
  rw [exteriorPowerSemilinearMap_wedge] <;> rfl

theorem exteriorPowerSemilinearMap_comp (n : ℕ) {υ : R →+* T}
    [RingHomCompTriple σ τ υ] (f : M →ₛₗ[σ] N) (g : N →ₛₗ[τ] P) :
    exteriorPowerSemilinearMap n (g.comp f : M →ₛₗ[υ] P) =
      (exteriorPowerSemilinearMap n g).comp (exteriorPowerSemilinearMap n f) := by
  apply exteriorPowerSemilinearMap_ext
  intro x
  simp only [LinearMap.comp_apply, exteriorPowerSemilinearMap_wedge] <;> rfl

end

end Uniruledness.AbelianCover
