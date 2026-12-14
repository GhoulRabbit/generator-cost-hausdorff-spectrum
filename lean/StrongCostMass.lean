import StrongCostDigits
import Mathlib.Tactic.LinearCombination

/-!
# Layer mass and observed suffixes
Here m is the number of free leading bits, so the basic family contains m+1
lamps. A match at level m+j+1 fixes the suffix of length j+1.
-/
namespace StrongCost
noncomputable section

def scale (m : ℕ) : ℝ := (1/2 : ℝ)^m

def level (n : ℕ) : ℝ := 3/4 * scale n

def matchMass (m : ℕ) (u : ℕ → Bool) (j : ℕ) : ℝ :=
  (2:ℝ)^m * (1 + bit (u j)) * (1/4 : ℝ)^(m+j+1)

def gain (m : ℕ) (u : ℕ → Bool) : ℝ :=
  ∑' j, (level (m+j) - matchMass m u j)

def loss (m : ℕ) : ℝ :=
  ∑' j : ℕ, ((j:ℝ)+1)*level (m+j)

theorem scale_pos (m : ℕ) : 0 < scale m := by unfold scale; positivity

theorem scale_add (m j : ℕ) : scale (m+j) = scale m * scale j := pow_add _ _ _

theorem scale_pair (m : ℕ) : scale (m+2) = scale m * (1/4) := by
  rw [scale_add]
  norm_num [scale]

theorem shift_level (m j : ℕ) : level (m+j) = scale m * level j := by
  simp only [level,scale_add]
  ring

theorem scale_total : HasSum scale 2 := by
  have a := hasSum_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)
  norm_num at a
  exact a

theorem scale_first : HasSum (fun j : ℕ => (j:ℝ)*scale j) 2 := by
  have a := hasSum_coe_mul_geometric_of_norm_lt_one (r:=(1/2:ℝ)) (by norm_num)
  norm_num at a
  exact a

theorem level_total : HasSum level (3/2) := by
  have a := scale_total.mul_left (3/4:ℝ)
  norm_num at a
  exact a

theorem total_mass :
    1 + (∑' j : ℕ, ((j:ℝ)+2)*level j) = 11/2 := by
  have h : HasSum (fun j : ℕ => ((j:ℝ)+2)*level j) (9/2) := by
    convert ((scale_first.add (scale_total.mul_left 2)).mul_left (3/4:ℝ)) using 1
    · funext n
      unfold level
      ring
    · norm_num
  rw [h.tsum_eq]
  norm_num

theorem loss_exact (m : ℕ) : loss m = 3*scale m := by
  have h : HasSum (fun j : ℕ => ((j:ℝ)+1)*level (m+j)) (3*scale m) := by
    convert (scale_first.add scale_total).mul_left (3/4*scale m) using 1
    · funext n
      rw [shift_level]
      unfold level
      ring
    · ring
  exact h.tsum_eq

theorem binary_shift (m j : ℕ) : (2:ℝ)^m*(1/4:ℝ)^(m+j+1) =
    scale m*(1/4:ℝ)^(j+1) := by
  rw [add_assoc,pow_add,← mul_assoc,← mul_pow]
  norm_num [scale]

theorem match_exact (m : ℕ) (u : ℕ → Bool) :
    HasSum (matchMass m u) (scale m * (1/3 + weight u)) := by
  have f : HasSum (fun j : ℕ => (1/4:ℝ)^(j+1)) (1/3) := by
    have g := (hasSum_geometric_of_lt_one (r:=(1/4:ℝ)) (by norm_num) (by norm_num)).mul_right
      (1/4:ℝ)
    norm_num at g
    simpa only [pow_succ] using g
  convert (f.add (bit_sum u)).mul_left (scale m) using 1
  funext n
  unfold matchMass
  linear_combination (1 + bit (u n)) * binary_shift m n

theorem gain_exact (m : ℕ) (u : ℕ → Bool) :
    gain m u = scale m * (7/6 - weight u) := by
  have h : HasSum (fun j : ℕ => level (m+j)) (scale m * (3/2)) := by
    simpa only [shift_level] using level_total.mul_left (scale m)
  unfold gain
  rw [(h.sub (match_exact m u)).tsum_eq]
  ring

end
end StrongCost

#print axioms StrongCost.scale_pos
#print axioms StrongCost.scale_add
#print axioms StrongCost.scale_pair
#print axioms StrongCost.shift_level
#print axioms StrongCost.scale_total
#print axioms StrongCost.scale_first
#print axioms StrongCost.level_total
#print axioms StrongCost.total_mass
#print axioms StrongCost.loss_exact
#print axioms StrongCost.binary_shift
#print axioms StrongCost.match_exact
#print axioms StrongCost.gain_exact
