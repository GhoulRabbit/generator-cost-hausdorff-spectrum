import StrongCostCut

/-!
# Flag comparison for simultaneous truncations of unequal lengths
The subspaces are kernels on any common finite source. The argument avoids
choosing Smith bases compatible with several different projections.
-/
namespace StrongCost
open Module

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem band_upper (A B C : Submodule F V) (ab : A ≤ B) (cb : C ≤ B) :
    finrank F A - finrank F (A ⊓ C : Submodule F V) ≤ finrank F B - finrank F C := by
  have s := Submodule.finrank_sup_add_finrank_inf_eq A C
  have t := Submodule.finrank_mono (sup_le ab cb)
  omega

theorem band_lower (A K : Submodule F V) (ka : K ≤ A) (S : V →ₗ[F] V)
    (into : LinearMap.range S ≤ A) :
    finrank F V - finrank F (K.comap S) ≤ finrank F A - finrank F K := by
  have a := LinearMap.finrank_range_add_finrank_ker (K.mkQ.comp S)
  have b := LinearMap.finrank_range_add_finrank_ker (K.mkQ.comp A.subtype)
  rw [LinearMap.ker_comp,Submodule.ker_mkQ] at a b
  have le : LinearMap.range (K.mkQ.comp S) ≤ LinearMap.range (K.mkQ.comp A.subtype) := by
    rw [LinearMap.range_comp, LinearMap.range_comp, A.range_subtype]
    exact Submodule.map_mono into
  have g := Submodule.finrank_mono le
  have t := Submodule.finrank_map_le A.subtype (K.comap A.subtype)
  rw [Submodule.map_comap_eq,A.range_subtype,inf_eq_right.mpr ka] at t
  omega

noncomputable def cod (A : Submodule F V) := finrank F V - finrank F A

theorem band_sandwich (A B C : Submodule F V) (ab : A ≤ B) (cb : C ≤ B)
    (S : V →ₗ[F] V) (into : LinearMap.range S ≤ A) :
    cod ((A ⊓ C : Submodule F V).comap S) ≤ cod (A ⊓ C) - cod A ∧
    cod (A ⊓ C) - cod A ≤ cod C - cod B := by
  have h := band_upper A B C ab cb
  have l := band_lower A (A ⊓ C) inf_le_left S into
  have ha := A.finrank_le
  have hb := B.finrank_le
  have hc := C.finrank_le
  have ht := (A ⊓ C : Submodule F V).finrank_le
  unfold cod
  omega

theorem smith_step (A B C : Submodule F V) (ab : A ≤ B) (cb : C ≤ B)
    (S : V →ₗ[F] V) (into : LinearMap.range S ≤ A) (r n m loss : ℕ)
    (upper : cod C ≤ r * (n+m))
    (old : r * n ≤ cod B + loss)
    (window : r * m ≤ cod ((A ⊓ C : Submodule F V).comap S) + loss) :
    let next := cod (A ⊓ C) - cod A
    r*m ≤ next + loss ∧ next ≤ r*m + loss := by
  have g := band_sandwich A B C ab cb S into
  rw [Nat.mul_add] at upper
  dsimp only
  omega

end StrongCost

#print axioms StrongCost.band_upper
#print axioms StrongCost.band_lower
#print axioms StrongCost.band_sandwich
#print axioms StrongCost.smith_step
