import StrongCostAssemble
import StrongCostCycle

/-!
# Uniform control across every interior grid point
Choosing two noninterfering sites removes possible left-hand cost spikes.
-/

namespace StrongCost

theorem nearby_mark : ∀ i : Fin 6, i.val < 4 → 0 ≤ mark i ∧ mark i ≤ 7 := by decide

theorem disjoint_sites (k : ℤ) (hk : 62 < k) (a b c d : Fin 6)
    (ha : a.val < 4) (hb : b.val < 4) (hc : c.val < 4) (hd : d.val < 4) :
    ¬ k ∣ 16 + (mark a - mark b) - (mark c - mark d) := by
  have i := nearby_mark a ha
  have j := nearby_mark b hb
  have l := nearby_mark c hc
  have n := nearby_mark d hd
  rintro ⟨z,e⟩
  rcases le_or_gt z 0 with u|u
  · have w := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ k by omega) u
    omega
  · have w := mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) (show 0 ≤ k by omega)
    rw [mul_one] at w
    omega

variable {p k C : ℕ} {P : ℕ → ℝ → Prop}

def PairSites (p k C : ℕ) (P : ℕ → ℝ → Prop) : Prop :=
  ∀ (j r s : ℕ) (y : ℝ), j+2 ≤ k → 1 ≤ r → Slots (p^r) s y →
    P (C+2*s) (((j:ℝ)+2*y)/k)

theorem interior (A : Sites p k C P) (two : PairSites p k C P)
    (j : ℕ) (hj : j+2 ≤ k) (y : ℝ) (hy : 0 ≤ y) (ht : y < 1) :
    ∃ b ≤ C+2*(140*p+12), P b (((j:ℝ)+y)/k) := by
  rcases hy.eq_or_lt with z|z
  · rw [← z,add_zero]
    exact ⟨C,by omega,A.off j (by omega)⟩
  obtain ⟨r,hr,h⟩ := uniform_far p A.primeBase (y/2) (by linarith) (by linarith)
  have q := two j r _ _ hj hr h
  rw [mul_div_cancel₀ y (by norm_num : (2:ℝ) ≠ 0)] at q
  exact ⟨_,le_rfl,q⟩

theorem compact_cost (A : Sites p k C P) (two : PairSites p k C P)
    (r : ℕ) (hr : 1 ≤ r) (hd : 40 ≤ p^r) (n : ℕ)
    (x : ℝ) (hx : 0 ≤ x) (ht : x < 1) (away : scale n ≤ 11/4*k*(1-x)) :
    ∃ b ≤ C+2*(140*p+12)+p^r*(n+3), P b x := by
  by_cases upper : (k:ℝ)*(1-x) ≤ 4/11
  · obtain ⟨m,_,lo,h⟩ := A.near r hr hd x upper ht
    have u : m ≤ n := by
      by_contra! u
      have v : scale m ≤ scale (n+1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) u
      rw [scale_add] at v
      have c : scale 1 = 1/2 := by norm_num [scale]
      rw [c] at v
      linarith [scale_pos n]
    have g : p^r*(m+3) ≤ p^r*(n+3) := Nat.mul_le_mul_left _ (by omega)
    exact ⟨_,by exact Nat.add_le_add (by omega : C ≤ C+2*(140*p+12)) g,h⟩
  obtain ⟨j,hj,y,hy,hu,eq⟩ := split_unit k A.many x hx ht
  have hk := A.many
  have real : (k:ℝ)*x = j+y := by
    rw [eq,mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)]
  rw [eq]
  by_cases room : j+2 ≤ k
  · obtain ⟨b,hb,e⟩ := interior A two j room y hy hu
    exact ⟨b,by omega,e⟩
  have g : (j:ℝ)+1 = k := by exact_mod_cast (show j+1 = k by omega)
  have t : y ≤ 7/11 := by linarith
  rcases hy.eq_or_lt with z|z
  · rw [← z,add_zero]
    exact ⟨C,by omega,A.off j hj⟩
  obtain ⟨a,ha,h⟩ := uniform_far p A.primeBase y z t
  exact ⟨C+(140*p+12),by omega,A.realize j a _ y hj ha h⟩

end StrongCost

#print axioms StrongCost.nearby_mark
#print axioms StrongCost.disjoint_sites
#print axioms StrongCost.interior
#print axioms StrongCost.compact_cost
