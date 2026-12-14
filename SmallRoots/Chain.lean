module

public import SmallRoots.SquareCount

/-! # The entire square locus from one increasing sequence -/
open Finset
open scoped Classical
namespace SmallRoots
public section
variable {n X : ℕ}

theorem tri_shift (n : ℕ) : B n=q (3*n+1) := by
  unfold B
  nlinarith [tri n,tri (3*n+1)]

theorem chain_square (i : ℕ) : IsSquare (q (chain i).1) := by
  rw [q,chain_identity,Nat.mul_div_cancel_left _ (by decide)]
  exact IsSquare.sq _

theorem chain_complete (n : ℕ) : IsSquare (q n) ↔ ∃ i, (chain i).1=n := by
  refine ⟨fun h => ?_,fun ⟨i,hi⟩ => hi ▸ chain_square i⟩
  have he : ∃ i, n ≤ (chain i).1 := ⟨n,chain_strict.id_le n⟩
  refine ⟨Nat.find he,?_⟩
  have hs := Nat.find_spec he
  rcases hs.eq_or_lt with hh|hh
  · exact hh.symm
  have hn : 0<Nat.find he := Nat.pos_of_ne_zero (fun e => by rw [e] at hh;simp [chain] at hh)
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [hi] at hh
  have ht := Nat.find_min he (show i < Nat.find he by omega)
  have he' : (chain i).1 < n := Nat.lt_of_not_ge ht
  have hp := square_spacing (show 0<n by omega) hh (Or.inl ⟨h,chain_square _⟩)
  have hb : (chain i).2≤(chain i).1 := by
    by_contra! h'
    have hc := Nat.pow_le_pow_left (show (chain i).1+1 ≤ (chain i).2 from h') 2
    nlinarith [chain_identity i]
  simp only [chain] at hp
  by_cases hx : 0<(chain i).1
  · have := square_spacing hx he' (Or.inl ⟨chain_square _,h⟩)
    omega
  omega

theorem square_chain (hn : 0<n) :
    (∃ w, fieldUnit (sf (D n)) w ∧ w^2=U n) ↔
      ∃ i, (chain i).1=n ∨ (chain i).1=3*n+1 := by
  rw [square_test hn,tri_shift,chain_complete,chain_complete,exists_or]

theorem square_table (n : ℕ) (hn : 1≤n) (hx : n≤20000) :
    n ∈ powers 2 20000 ↔ n ∈ ({1,8,16,49,288,560,1681,9800,19040}:Finset ℕ) := by
  rw [powers,mem_filter,square_chain hn,and_iff_right (mem_Icc.mpr ⟨hn,hx⟩)]
  have he : (∃ i, (chain i).1=n ∨ (chain i).1=3*n+1) ↔
      ∃ i : Fin 8, (chain i).1=n ∨ (chain i).1=3*n+1 := by
    constructor
    · rintro ⟨i,hi⟩
      have hh : i < 8 := chain_strict.lt_iff_lt.mp (by
        change (chain i).1 < (chain 8).1
        rw [show (chain 8).1=332928 by decide +kernel]
        omega)
      exact ⟨⟨i,hh⟩,hi⟩
    exact fun ⟨i,hi⟩ => ⟨i,hi⟩
  rw [he]
  simp [Fin.exists_fin_succ,chain]
  omega

end
end SmallRoots
