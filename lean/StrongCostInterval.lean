import StrongCostSlots

/-!
# A constructive covering of the open interval
Near the upper endpoint the residue count is fixed. The layer count grows
by one each time the remaining deficit is halved.
-/
namespace StrongCost
noncomputable section

theorem dyadic (y : ℝ) (hy : 0 < y) (ht : y ≤ 2) :
    ∃ m : ℕ, scale m ≤ y ∧ y ≤ 2 * scale m := by
  have hh : 1 ≤ 2/y := by rw [le_div_iff₀ hy]; linarith
  obtain ⟨m,a,b⟩ := exists_nat_pow_near hh (by norm_num : 1 < (2:ℝ))
  rw [le_div_iff₀ hy] at a
  rw [div_lt_iff₀ hy,pow_succ] at b
  refine ⟨m,?_,?_⟩
  · unfold scale
    rw [div_pow,one_pow,div_le_iff₀ (by positivity : (0:ℝ) < 2^m)]
    linarith
  · unfold scale
    rw [div_pow,one_pow,← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ) < 2^m)]
    linarith

def Slots (d s : ℕ) (x : ℝ) : Prop :=
  (∃ j : ℕ, j+12 ≤ d ∧ 2*j+12 ≤ s ∧ ∃ a b c : ℕ → Bool,
    (11/2:ℝ)*d*x = farGain j a b c) ∨
  (∃ m j k : ℕ, j+k+9 = d ∧ j*(m+1) + k*(m+3) + 9*(m+2) ≤ s ∧
    ∃ a b c : ℕ → Bool, (11/2:ℝ)*d*(1-x) = nearLoss m j k a b c)

theorem near_control (d : ℕ) (hd : 40 ≤ d) (x : ℝ)
    (hx : 7/11 ≤ x) (ht : x < 1) :
    ∃ m : ℕ, scale m ≤ 11/2*(1-x) ∧ 11/2*(1-x) ≤ 2 * scale m ∧
    Slots d (d*(m+3)) x := by
  obtain ⟨m,a,b⟩ := dyadic (11/2*(1-x)) (by linarith) (by linarith)
  have e : 0 ≤ (d:ℝ) := by positivity
  have u : (d:ℝ) * scale m ≤ 11/2*d*(1-x) := by
    linarith only [mul_le_mul_of_nonneg_left a e]
  have v : (11/2:ℝ)*d*(1-x) ≤ 2*d*scale m := by
    linarith only [mul_le_mul_of_nonneg_left b e]
  obtain ⟨j,k,hjk,b₁,b₂,b₃,h⟩ := near_slots d hd m _ u v
  refine ⟨m,a,b,Or.inr ⟨m,j,k,hjk,?_,b₁,b₂,b₃,h⟩⟩
  rw [← hjk,add_mul,add_mul]
  gcongr <;> omega

theorem large_power (p : ℕ) (hp : 2 ≤ p) (B : ℝ) :
    ∃ r : ℕ, 1 ≤ r ∧ B ≤ ((p^r : ℕ):ℝ) := by
  obtain ⟨m,hm⟩ := exists_nat_gt B
  refine ⟨m+1,by omega,?_⟩
  have h : m < p^(m+1) := calc
    m < m+1 := Nat.lt_succ_self _
    _ < 2^(m+1) := Nat.lt_two_pow_self
    _ ≤ p^(m+1) := Nat.pow_le_pow_left hp _
  exact hm.le.trans (by exact_mod_cast h.le)

theorem uniform_far (p : ℕ) (hp : 2 ≤ p) (x : ℝ) (hx : 0 < x) (ht : x ≤ 7/11) :
    ∃ r : ℕ, 1 ≤ r ∧ Slots (p^r) (140*p+12) x := by
  have pp : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p from hp)
  let z : ℝ := max 80 (20/(11*x))
  have hz : (80:ℝ) ≤ z := le_max_left _ _
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near (by linarith : 1 ≤ z) pp
  let d := p^(n+1)
  have high : z ≤ (d:ℝ) := by simpa only [d,Nat.cast_pow] using hi.le
  have hd : 80 ≤ d := by exact_mod_cast hz.trans high
  have f : 20/(11*x) ≤ (d:ℝ) := (le_max_right _ _).trans high
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 11*x)] at f
  have c : (0:ℝ) ≤ d := by positivity
  have g : z*x ≤ 80*(7/11) := by
    unfold z
    rw [max_mul_of_nonneg _ _ hx.le]
    refine max_le (by linarith) ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ)<11*x)]
    linarith
  have bound : (d:ℝ)*x ≤ 80*(7/11)*(p:ℝ) := by
    unfold d
    rw [Nat.cast_pow,pow_succ,mul_right_comm ((p:ℝ)^n) (p:ℝ) x]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right lo hx.le).trans g)
      (by positivity)
  obtain ⟨j,hj,a,b,e,eq⟩ := far_slots d hd (11/2*d*x)
    (by linarith) (by linarith only [mul_le_mul_of_nonneg_right ht c])

  -- The number of basic slots must be bounded for the particular witnesses.
  have min_g : 0 ≤ farGain 0 a b e := by
    have sg (u : ℕ → Bool) : weight u ≤ 1/3 := by
      have v := (hasSum_geometric_of_lt_one (r:=(1/4:ℝ)) (by norm_num)
        (by norm_num)).mul_right (1/4:ℝ)
      norm_num at v
      apply hasSum_le (fun i => ?_) (bit_sum u) v
      rw [pow_succ]
      exact mul_le_of_le_one_left (by positivity) (bit_bounds _).2
    simp only [farGain,triple,gain_exact,scale,Nat.cast_zero,pow_zero]
    linarith [sg a,sg b,sg e]
  have rel : farGain j a b e = 4*j + farGain 0 a b e := by
    simp only [farGain,loss_exact,scale]
    push_cast
    ring
  have jcost : 2*j+12 ≤ 140*p+12 := by
    have k : 2*(j:ℝ)+12 ≤ 140*(p:ℝ)+12 := by linarith
    exact_mod_cast k
  exact ⟨n+1,by omega,Or.inl ⟨j,hj,jcost,a,b,e,eq⟩⟩

theorem all_slots (p : ℕ) (hp : 2 ≤ p) (x : ℝ) (hx : 0 < x) (ht : x < 1) :
    ∃ r s : ℕ, 1 ≤ r ∧ Slots (p^r) s x := by
  obtain ⟨r,hr,hd⟩ := large_power p hp (max 80 (20/(11*x)))
  have h : 80 ≤ p^r := by exact_mod_cast (le_max_left _ _).trans hd
  by_cases t : 7/11 ≤ x
  · obtain ⟨m,_,_,hs⟩ := near_control (p^r) (by omega) x t ht
    exact ⟨r,_,hr,hs⟩
  · have f : 20/(11*x) ≤ ((p^r : ℕ):ℝ) := (le_max_right _ _).trans hd
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 11*x)] at f
    have c : (0:ℝ) ≤ ((p^r:ℕ):ℝ) := by positivity
    obtain ⟨j,hj,a,b,g,e⟩ := far_slots (p^r) h (11/2*((p^r:ℕ):ℝ)*x)
      (by linarith) (by linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge t) c])
    exact ⟨r,2*j+12,hr,Or.inl ⟨j,hj,le_rfl,a,b,g,e⟩⟩

end
end StrongCost

#print axioms StrongCost.dyadic
#print axioms StrongCost.near_control
#print axioms StrongCost.large_power
#print axioms StrongCost.uniform_far
#print axioms StrongCost.all_slots
