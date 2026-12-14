import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.FieldTheory.Minpoly.Field

open Module

/-!
# Reduction at zero of the tilted coefficient field
-/
namespace StrongCost

variable {F A D : Type*} [Field F] [CommRing A] [Algebra F A]

theorem twist_power (p r : ℕ) [Fact (Nat.Prime p)] [CharP A p] (x u : A)
    (kill : u^(p^r) = 0) : ((1+x)*(1+u)-1)^(p^r) = x^(p^r) := by
  rw [sub_pow_char_pow _ _ r (p:=p),mul_pow,add_pow_char_pow _ _ p r,
    add_pow_char_pow _ _ p r,kill]
  simp

theorem bounded_powers (x : A) (n : ℕ) (hn : 0 < n) (a : F)
    (rel : x^n = algebraMap F A a) (j : ℕ) :
    x^j ∈ Submodule.span F (Set.range (fun i : Fin n => x^i.val)) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases h : j < n
    · exact Submodule.subset_span ⟨⟨j,h⟩,rfl⟩
    have r := ih (j-n) (by omega)
    have g := Submodule.smul_mem (Submodule.span F (Set.range (fun i : Fin n => x^i.val))) a r
    rw [Algebra.smul_def,← rel,← pow_add,Nat.add_sub_of_le (by omega : n ≤ j)] at g
    exact g

theorem bounded_basis (x : A) (n : ℕ) (hn : 0 < n) (a : F)
    (rel : x^n = algebraMap F A a) :
    (Algebra.adjoin F {x}).toSubmodule =
      Submodule.span F (Set.range (fun i : Fin n => x^i.val)) := by
  apply le_antisymm
  · rw [Algebra.adjoin_eq_span,← Submonoid.powers_eq_closure,Submodule.span_le]
    intro y hy
    obtain ⟨j,rfl⟩ := (Submonoid.mem_powers_iff y x).mp hy
    exact bounded_powers x n hn a rel j
  · rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact (Algebra.adjoin F {x}).pow_mem (Algebra.subset_adjoin (Set.mem_singleton x)) _

/-- The target is the residue field of dimension n over F. -/
theorem field_reduction (x : A) (n : ℕ) (hn : 0 < n) (a : F)
    (rel : x^n = algebraMap F A a)
    [Field D] [Algebra F D] [FiniteDimensional F D]
    (ev : Algebra.adjoin F {x} →ₐ[F] D) (surj : Function.Surjective ev)
    (deg : finrank F D = n) : Function.Bijective ev := by
  have basis := bounded_basis x n hn a rel
  letI : Module.Finite F ↥(Algebra.adjoin F {x}) := by
    change Module.Finite F ↥((Algebra.adjoin F {x}).toSubmodule)
    rw [basis]
    exact Module.Finite.span_of_finite F (Set.finite_range _)
  have bound : finrank F ↥(Algebra.adjoin F {x}) ≤ n := by
    change finrank F ↥((Algebra.adjoin F {x}).toSubmodule) ≤ n
    rw [basis]
    simpa only [Fintype.card_fin] using
      (finrank_range_le_card (R:=F) (fun i : Fin n => x^i.val))
  have low := ev.toLinearMap.finrank_range_le
  rw [LinearMap.range_eq_top.mpr (show Function.Surjective ev.toLinearMap from surj),
    finrank_top] at low
  have eq := le_antisymm (bound.trans deg.ge) low
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq
    (f:=ev.toLinearMap)).mpr surj,surj⟩

end StrongCost

#print axioms StrongCost.twist_power
#print axioms StrongCost.bounded_powers
#print axioms StrongCost.bounded_basis
#print axioms StrongCost.field_reduction
