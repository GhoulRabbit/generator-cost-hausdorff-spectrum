import StrongCostDirections
import Mathlib.Tactic.Linarith

/-!
# Noncancellation for widely separated exponents
Only the order on nonzero scalars is used.
-/
namespace StrongCost
variable {F : Type*} [Field F]

structure OrdLaw (F : Type*) [Field F] where
  ord : F → ℤ
  product : ∀ {a b}, a ≠ 0 → b ≠ 0 → ord (a*b) = ord a + ord b
  separate : ∀ {a b}, a ≠ 0 → b ≠ 0 → ord a < ord b →
    a+b ≠ 0 ∧ ord (a+b) = ord a

namespace OrdLaw
variable (o : OrdLaw F)

def Band (lo hi : ℤ) (x : F) : Prop :=
  x ≠ 0 → lo ≤ o.ord x ∧ o.ord x ≤ hi

theorem shift {a q : F} {lo hi : ℤ} (h : o.Band lo hi a) (hq : q ≠ 0) :
    o.Band (lo+o.ord q) (hi+o.ord q) (q*a) := by
  intro nz
  have na : a ≠ 0 := fun e => nz (by simp [e])
  rw [o.product hq na]
  obtain ⟨h₁,h₂⟩ := h na
  constructor <;> linarith

theorem combine {a b : F} {l h r t : ℤ} (ha : o.Band l h a)
    (hb : o.Band r t b) (lh : l ≤ h) (hr : h < r) (rt : r ≤ t) :
    o.Band l t (a+b) ∧ (a+b = 0 ↔ a = 0 ∧ b = 0) := by
  by_cases s : a = 0
  · rw [s,zero_add,eq_self_iff_true,true_and]
    exact ⟨fun e => ⟨by linarith [(hb e).1],(hb e).2⟩,Iff.rfl⟩
  by_cases u : b = 0
  · rw [u,add_zero,eq_self_iff_true,and_true]
    exact ⟨fun e => ⟨(ha e).1,by linarith [(ha e).2]⟩,Iff.rfl⟩
  obtain ⟨ne,eq⟩ := o.separate s u (by linarith [(ha s).2,(hb u).1])
  exact ⟨fun _ => ⟨by linarith [(ha s).1],by linarith [(ha s).2]⟩,
    ⟨fun e => (ne e).elim,fun e => (s e.1).elim⟩⟩

theorem four {a b c d q r : F} {H : ℤ} (hn : 0 ≤ H)
    (ha : o.Band (-H) H a) (hb : o.Band (-H) H b)
    (hc : o.Band (-H) H c) (hd : o.Band (-H) H d)
    (nq : q ≠ 0) (nr : r ≠ 0) (g : 2*H < o.ord q) (t : o.ord q + 2*H < o.ord r) :
    o.Band (-H) (H+o.ord q+o.ord r) (a+q*b+r*c+q*r*d) ∧
    (a+q*b+r*c+q*r*d = 0 ↔ ((a = 0 ∧ b = 0) ∧ c = 0) ∧ d = 0) := by
  have e := o.combine ha (o.shift hb nq) (by linarith) (by linarith) (by linarith)
  have f := o.combine e.1 (o.shift hc nr) (by linarith) (by linarith) (by linarith)
  have k := o.shift hd (mul_ne_zero nq nr)
  rw [o.product nq nr,← add_assoc,← add_assoc] at k
  have w := o.combine f.1 k (by linarith) (by linarith) (by linarith)
  exact ⟨w.1,by rw [w.2,f.2,e.2]; simp [mul_eq_zero,nq,nr]⟩

theorem three {a b c q : F} {H : ℤ} (hn : 0 ≤ H)
    (ha : o.Band (-H) H a) (hb : o.Band (-H) H b)
    (hc : o.Band (-H) H c) (nq : q ≠ 0) (g : 2*H < o.ord q) :
    o.Band (-H) (H+o.ord q+o.ord q) (a+q*b+q^2*c) ∧
    (a+q*b+q^2*c = 0 ↔ (a = 0 ∧ b = 0) ∧ c = 0) := by
  have e := o.combine ha (o.shift hb nq) (by linarith) (by linarith) (by linarith)
  have k := o.shift hc (mul_ne_zero nq nq)
  rw [o.product nq nq,← add_assoc,← add_assoc] at k
  have w := o.combine e.1 k (by linarith) (by linarith) (by linarith)
  rw [sq]
  exact ⟨w.1,by rw [w.2,e.2]; simp [mul_eq_zero,nq]⟩

end OrdLaw
end StrongCost

#print axioms StrongCost.OrdLaw.shift
#print axioms StrongCost.OrdLaw.combine
#print axioms StrongCost.OrdLaw.four
#print axioms StrongCost.OrdLaw.three
