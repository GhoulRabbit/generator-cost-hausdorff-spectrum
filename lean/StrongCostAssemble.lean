import StrongCostGap
import StrongCostInterval

/-!
# Passing from a controllable coordinate to a full spectrum
The relation P b x means that x is attained with at most b generators.
Here it is an explicit input, not a definition of subgroup dimension.
-/
namespace StrongCost

theorem split_unit (k : ℕ) (hk : 0 < k) (x : ℝ) (hx : 0 ≤ x) (ht : x < 1) :
    ∃ j : ℕ, j < k ∧ ∃ y : ℝ, 0 ≤ y ∧ y < 1 ∧ x = (j+y)/k := by
  have h : (0:ℝ) < k := by positivity
  let j := ⌊(k:ℝ)*x⌋₊
  have pos : 0 ≤ (k:ℝ)*x := by positivity
  have lo : (j:ℝ) ≤ k*x := Nat.floor_le pos
  have hi : (k:ℝ)*x < j+1 := Nat.lt_floor_add_one _
  have top : j < k := (Nat.floor_lt pos).mpr (by nlinarith)
  exact ⟨j,top,k*x-j,by linarith,by linarith,(eq_div_iff h.ne').mpr (by ring)⟩

structure Sites (p k C : ℕ) (P : ℕ → ℝ → Prop) : Prop where
  primeBase : 2 ≤ p
  many : 0 < k
  one : P 2 1
  off : ∀ j : ℕ, j < k → P C ((j:ℝ)/k)
  realize : ∀ (j r s : ℕ) (y : ℝ), j < k → 1 ≤ r → Slots (p^r) s y →
    P (C+s) (((j:ℝ)+y)/k)

namespace Sites

variable {p k C : ℕ} {P : ℕ → ℝ → Prop}

theorem full (A : Sites p k C P) (x : ℝ) (hx : 0 ≤ x) (ht : x ≤ 1) :
    ∃ b, P b x := by
  rcases ht.eq_or_lt with e|e
  · exact ⟨2,e.symm ▸ A.one⟩
  obtain ⟨j,hj,y,hy,hy',eq⟩ := split_unit k A.many x hx e
  rw [eq]
  rcases hy.eq_or_lt with z|z
  · rw [← z,add_zero]
    exact ⟨C,A.off j hj⟩
  obtain ⟨r,s,h,hs⟩ := all_slots p A.primeBase y z hy'
  exact ⟨_,A.realize j r s y hj h hs⟩

theorem near (A : Sites p k C P) (r : ℕ) (hr : 1 ≤ r) (hd : 40 ≤ p^r)
    (x : ℝ) (hx : (k:ℝ)*(1-x) ≤ 4/11) (ht : x < 1) :
    ∃ m : ℕ, scale m ≤ 11/2*k*(1-x) ∧ 11/2*k*(1-x) ≤ 2*scale m ∧
      P (C+p^r*(m+3)) x := by
  have hk := A.many
  have pos : (0:ℝ) < k := by positivity
  let y : ℝ := 1-k*(1-x)
  have a : 7/11 ≤ y := by dsimp [y]; linarith
  have b : y < 1 := sub_lt_self _ (mul_pos pos (sub_pos.mpr ht))
  obtain ⟨m,lo,hi,h⟩ := near_control (p^r) hd y a b
  have g := A.realize (k-1) r _ y (by omega) hr h
  have eq : (((k-1:ℕ):ℝ)+y)/k = x := by
    rw [Nat.cast_sub hk,Nat.cast_one,div_eq_iff pos.ne']
    dsimp [y]
    ring
  rw [eq] at g
  unfold y at lo hi
  exact ⟨m,by linarith,by linarith,g⟩

end Sites

theorem missing (k s b : ℕ) (hk : 0 < k) (P : ℕ → ℝ → Prop)
    (bound : ∀ x, P b x → x = 1 ∨ x ≤ 1 - gap k s) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ ¬P b x := by
  have h := gap_pos k s hk
  let t := min (1/2:ℝ) (gap k s/2)
  have l : 0 < t := lt_min (by norm_num) (by linarith)
  have u : t ≤ 1/2 := min_le_left _ _
  have v : t ≤ gap k s/2 := min_le_right _ _
  refine ⟨1-t,by linarith,by linarith,fun q => ?_⟩
  rcases bound _ q with e|e <;> linarith

end StrongCost

#print axioms StrongCost.split_unit
#print axioms StrongCost.Sites.full
#print axioms StrongCost.Sites.near
#print axioms StrongCost.missing
