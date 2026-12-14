import StrongCostMass

/-!
# Fitting the interval of deficits with disjoint residue classes
The two identities count all reserved slots, including the unused ones.
-/
namespace StrongCost
noncomputable section

def triple (m : ℕ) (a b c : ℕ → Bool) : ℝ := gain m a + gain m b + gain m c

theorem triple_gain (m : ℕ) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) :
    triple m (code 1 t) (code 2 t) (code 3 t) = scale m * (7/2 - t) := by
  simp only [triple,gain_exact]
  linear_combination -scale m * exact_code t ht

/-- Nine variable slots and d−9 choices between two layer counts. -/
theorem mesh (d : ℕ) (hd : 40 ≤ d) (y : ℝ) (hy : d ≤ y) (hy' : y ≤ 2*d) :
    ∃ j k : ℕ, j+k+9 = d ∧ ∃ t : ℝ, (0 ≤ t ∧ t ≤ 1) ∧
    y = 3*j + 3/4*k + 33/2 + 3*t := by
  have h : (40:ℝ) ≤ d := by exact_mod_cast hd
  let z : ℝ := (y - 3/4*d - 39/4) * (4/9)
  have hz : 0 ≤ z := by dsimp [z]; linarith
  let j := ⌊z⌋₊
  have le : (j:ℝ) ≤ z := Nat.floor_le hz
  have lt : z < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have size : j+9 ≤ d := by
    have hl : (j:ℝ)+9 ≤ d := by unfold z at le; linarith
    exact_mod_cast hl
  let k := d - (j+9)
  have hk : j+k+9 = d := by dsimp [k]; omega
  have eq : (j:ℝ)+k+9 = d := by exact_mod_cast hk
  refine ⟨j,k,hk,(z-j)*(3/4),⟨by linarith,by linarith⟩,?_⟩
  unfold z
  linarith

def nearLoss (m j k : ℕ) (a b c : ℕ → Bool) : ℝ :=
  j*loss m + k*loss (m+2) + 3*(3*loss m - triple m a b c)

theorem near_slots (d : ℕ) (hd : 40 ≤ d) (m : ℕ) (w : ℝ)
    (h : d * scale m ≤ w) (h' : w ≤ 2*d*scale m) :
    ∃ j k : ℕ, j+k+9 = d ∧ ∃ a b c : ℕ → Bool, w = nearLoss m j k a b c := by
  have s := scale_pos m
  obtain ⟨j,k,hjk,t,ht,eq⟩ := mesh d hd (w / scale m)
    ((le_div_iff₀ s).mpr h) ((div_le_iff₀ s).mpr h')
  refine ⟨j,k,hjk,code 1 t,code 2 t,code 3 t,?_⟩
  rw [(div_eq_iff s.ne').mp eq]
  simp only [nearLoss,triple_gain m _ ht,loss_exact,scale_pair]
  ring

/-- Four equal triples and j two-layer slots. -/
def farGain (j : ℕ) (a b c : ℕ → Bool) : ℝ :=
  j * ((11/2:ℝ) - loss 1) + 4*triple 0 a b c

theorem far_slots (d : ℕ) (hd : 80 ≤ d) (w : ℝ)
    (h : 10 ≤ w) (h' : w ≤ 7/2*d) :
    ∃ j : ℕ, j+12 ≤ d ∧ ∃ a b c : ℕ → Bool, w = farGain j a b c := by
  have h₀ : (80:ℝ) ≤ d := by exact_mod_cast hd
  let z := (w-10)/4
  let j := ⌊z⌋₊
  have le : (j:ℝ) ≤ z := Nat.floor_le (by dsimp [z]; linarith)
  have lt : z < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hj : j+12 ≤ d := by
    have hl : (j:ℝ)+12 ≤ d := by unfold z at le; linarith
    exact_mod_cast hl
  let t : ℝ := 1 + j - z
  have ht : 0 ≤ t ∧ t ≤ 1 := by dsimp [t]; constructor <;> linarith
  refine ⟨j,hj,code 1 t,code 2 t,code 3 t,?_⟩
  rw [farGain,triple_gain _ _ ht,loss_exact]
  unfold t z scale
  ring

end
end StrongCost

#print axioms StrongCost.triple_gain
#print axioms StrongCost.mesh
#print axioms StrongCost.near_slots
#print axioms StrongCost.far_slots
