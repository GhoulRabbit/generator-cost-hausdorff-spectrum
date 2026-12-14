import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Abel

/-!
# A sparse tuple on a cycle
Labels 0,1,2,3 carry three basis vectors and their sum. Labels 4,5
carry the two lamp generators.
-/
namespace StrongCost

def mark (i : Fin 6) : ℤ := (2:ℤ)^i.val - 1

theorem mark_range : ∀ i, 0 ≤ mark i ∧ mark i ≤ 31 := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem positive_unique :
    ∀ i j a b : Fin 6, i ≠ j → mark i - mark j = mark a - mark b → i = a ∧ j = b := by
  decide

def Fits (k δ : ℤ) (i j : Fin 6) := k ∣ δ - (mark i - mark j)

theorem overlap {k δ : ℤ} (hk : 62 < k) {i j a b : Fin 6}
    (p : Fits k δ i j) (q : Fits k δ a b) (ne : i ≠ j) : i = a ∧ j = b := by
  apply positive_unique i j a b ne
  have u := mark_range i
  have v := mark_range j
  have s := mark_range a
  have t := mark_range b
  unfold Fits at p q
  obtain ⟨c,r⟩ := Int.dvd_sub q p
  rcases lt_trichotomy c 0 with h|h|h
  · have z : k*c ≤ k*(-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [mul_neg_one] at z
    omega
  · rw [h,mul_zero] at r
    omega
  · have z : k*1 ≤ k*c := mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [mul_one] at z
    omega

theorem single_hit {k : ℤ} (hk : 62 < k) {i j : Fin 6} (h : i ≠ j) :
    Fits k (mark i-mark j) i j ∧
      ∀ a b, Fits k (mark i-mark j) a b → i = a ∧ j = b := by
  have p : Fits k (mark i-mark j) i j := by simp [Fits]
  exact ⟨p,fun _ _ q => overlap hk p q h⟩

def Untouched (k δ : ℤ) (i : Fin 6) : Prop := ∀ j, ¬ Fits k δ i j

theorem one_missing {k δ : ℤ} (hk : 62 < k) (diff : ¬ k ∣ δ)
    {i a : Fin 6} (h : i ≠ a) : Untouched k δ i ∨ Untouched k δ a := by
  by_contra! t
  have one := t.1
  have two := t.2
  unfold Untouched at one two
  push_neg at one two
  obtain ⟨j,p⟩ := one
  obtain ⟨b,q⟩ := two
  have ne : i ≠ j := by
    rintro rfl
    simp [Fits,diff] at p
  exact h (overlap hk p q ne).1

theorem all_directions {k δ : ℤ} (hk : 62 < k) (diff : ¬ k ∣ δ)
    {D : Type*} [AddCommGroup D] (M : AddSubgroup D) (x y u : D)
    (a : Untouched k δ 0 → x ∈ M) (b : Untouched k δ 1 → y ∈ M)
    (c : Untouched k δ 2 → u ∈ M) (d : Untouched k δ 3 → x+y+u ∈ M) :
    x ∈ M ∧ y ∈ M ∧ u ∈ M := by
  by_cases z : Untouched k δ 0
  · by_cases t : Untouched k δ 1
    · rcases one_missing hk diff (show (2:Fin 6) ≠ 3 by decide) with f|f
      · exact ⟨a z,b t,c f⟩
      · exact ⟨a z,b t,by simpa using M.sub_mem (d f) (M.add_mem (a z) (b t))⟩
    · have hu := c ((one_missing hk diff (by decide : (1:Fin 6) ≠ 2)).resolve_left t)
      have hs := d ((one_missing hk diff (by decide : (1:Fin 6) ≠ 3)).resolve_left t)
      exact ⟨a z,by simpa using M.sub_mem (M.sub_mem hs hu) (a z),hu⟩
  · have hy := b ((one_missing hk diff (by decide : (0:Fin 6) ≠ 1)).resolve_left z)
    have hu := c ((one_missing hk diff (by decide : (0:Fin 6) ≠ 2)).resolve_left z)
    have hs := d ((one_missing hk diff (by decide : (0:Fin 6) ≠ 3)).resolve_left z)
    exact ⟨by simpa using M.sub_mem (M.sub_mem hs hu) hy,hy,hu⟩

end StrongCost

#print axioms StrongCost.mark_range
#print axioms StrongCost.positive_unique
#print axioms StrongCost.overlap
#print axioms StrongCost.single_hit
#print axioms StrongCost.one_missing
#print axioms StrongCost.all_directions
