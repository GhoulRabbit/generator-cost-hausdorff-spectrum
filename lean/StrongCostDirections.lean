import Mathlib.Algebra.Field.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Coincidence of the two-parameter pencils
-/
namespace StrongCost

variable {F L : Type*} [Field F]

def wedge (a b : L → F) (i j : L) := a i * b j - a j * b i

def testForm (x y : L → F) (q : F) (i : L) := x i + q * y i

def Linked (x y x' y' : L → F) : Prop :=
  ∃ c : F, ∀ i, x' i = c * x i ∧ y' i = c * y i

theorem cross_terms (x y x' y' : L → F) (q r : F) (i j : L) :
    wedge (testForm x y q) (testForm x' y' r) i j =
      wedge x x' i j + q * wedge y x' i j + r * wedge x y' i j +
        q*r*wedge y y' i j := by
  unfold wedge testForm
  ring

theorem same_terms (x y x' y' : L → F) (q : F) (i j : L) :
    wedge (testForm x y q) (testForm x' y' q) i j =
      wedge x x' i j + q * (wedge y x' i j + wedge x y' i j) +
        q^2*wedge y y' i j := by
  unfold wedge testForm
  ring

theorem pure_scalar (x z : L → F) (nz : ∃ i, x i ≠ 0)
    (h : ∀ i j, wedge x z i j = 0) : ∃ c : F, ∀ j, z j = c * x j := by
  obtain ⟨i,hi⟩ := nz
  refine ⟨z i / x i, fun j => ?_⟩
  have g := h i j
  unfold wedge at g
  field_simp
  linear_combination g

theorem proportional (x y x' y' : L → F)
    (active : ∃ i j, wedge x y i j ≠ 0)
    (a : ∀ i j, wedge x x' i j = 0)
    (b : ∀ i j, wedge y x' i j + wedge x y' i j = 0)
    (c : ∀ i j, wedge y y' i j = 0) : Linked x y x' y' := by
  obtain ⟨i,j,h⟩ := active
  have nx : ∃ i, x i ≠ 0 := by
    by_contra! z
    exact h (by simp [wedge,z])
  have ny : ∃ i, y i ≠ 0 := by
    by_contra! z
    exact h (by simp [wedge,z])
  obtain ⟨s,u⟩ := pure_scalar x x' nx a
  obtain ⟨t,v⟩ := pure_scalar y y' ny c
  have e : (t-s)*wedge x y i j = 0 := by
    have f := b i j
    simp only [wedge,u,v] at f
    unfold wedge
    linear_combination f
  have same := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right h)
  exact ⟨s,fun i => ⟨u i,by rw [← same,v]⟩⟩

theorem distinct_terms (x y x' : L → F)
    (active : ∃ i j, wedge x y i j ≠ 0) (live : ∃ i, x' i ≠ 0) :
    ∃ i j, wedge x x' i j ≠ 0 ∨ wedge y x' i j ≠ 0 := by
  by_contra! z
  obtain ⟨i,j,h⟩ := active
  have nx : ∃ i, x i ≠ 0 := by
    by_contra! e
    exact h (by simp [wedge,e])
  obtain ⟨s,u⟩ := pure_scalar x x' nx (fun a b => (z a b).1)
  obtain ⟨k,hk⟩ := live
  have hs : s ≠ 0 := fun f => hk (by rw [u,f,zero_mul])
  apply mul_ne_zero hs h
  have f := (z i j).2
  simp only [wedge,u] at f
  unfold wedge
  linear_combination -f

theorem isolate_pair {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (a b : M →ₗ[R] R) (i j : M) :
    b (b j • i - b i • j) = 0 ∧
    a (b j • i - b i • j) = a i * b j - a j * b i := by
  simp only [map_sub,map_smul,smul_eq_mul]
  constructor <;> ring

end StrongCost

#print axioms StrongCost.cross_terms
#print axioms StrongCost.same_terms
#print axioms StrongCost.pure_scalar
#print axioms StrongCost.proportional
#print axioms StrongCost.distinct_terms
#print axioms StrongCost.isolate_pair
