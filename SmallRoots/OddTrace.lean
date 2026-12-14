module

public import SmallRoots.SquareCount

/-! # Odd powers and integral points in the trace plane -/
open Finset
open scoped Classical
namespace SmallRoots
@[expose] public section

/-- Trace polynomial evaluated at an integer, with norm one. -/
def dickson (x : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => x
  | k+2 => x*dickson x (k+1)-dickson x k

/-- The integral trace equation, without changing variables. -/
def curve (p n x : ℕ) := ((6*n+3:ℕ):ℤ)^2=2*dickson x p+5

end
public section
variable {n X p x : ℕ} {a b : ℝ}

theorem dickson_trace (h : a*b=1) (hx : a+b=x) (j : ℕ) :
    (dickson x j:ℝ)=a^j+b^j := by
  induction j using Nat.twoStepInduction with
  | zero => norm_num [dickson]
  | one => simpa [dickson] using hx.symm
  | more j h₀ h₁ =>
    rw [dickson,Int.cast_sub,Int.cast_mul,Int.cast_natCast,h₁,h₀,← hx,pow_succ a (j+1),
      pow_succ b (j+1),pow_succ a j,pow_succ b j]
    linear_combination (a^j+b^j)*h

theorem curve_iff (n x p : ℕ) : curve p n x ↔ dickson x p=2*(A n:ℤ) := by
  have he : ((6*n+3:ℕ):ℤ)^2=4*A n+5 := by unfold A;push_cast;ring
  unfold curve
  rw [he];omega

theorem curve_unique {m : ℕ} (h : curve p n x) (h' : curve p m x) : n=m := by
  have he : ((6*n+3:ℕ):ℤ)^2=((6*m+3:ℕ):ℤ)^2 := h.trans h'.symm
  have hs : (6*n+3)^2=(6*m+3)^2 := by exact_mod_cast he
  have := Nat.pow_left_injective (by decide : 2≠0) hs
  omega

theorem U_size (hn : 0<n) (hx : n≤X) : U n < 38*(X:ℝ)^2 := by
  have hh : 2*A n ≤ 38*X^2 := by unfold A;nlinarith [Nat.pow_le_pow_left hx 2]
  exact (U_bounds hn).2.trans_le (by exact_mod_cast hh)

theorem odd_trace (hp : Odd p) (h : n ∈ powers p X) :
    ∃ x : ℕ, 3≤x ∧ curve p n x ∧ (x-1)^p<38*X^2 ∧ p≤Nat.log 2 (38*X^2) := by
  obtain ⟨hn,w,⟨v,hv⟩,hw⟩ := mem_filter.mp h
  obtain ⟨hn,hx⟩ := mem_Icc.mp hn
  have hu : 1<w := by
    by_contra! h
    have hh := hp.strictMono_pow.monotone h
    simp only [one_pow,hw] at hh
    linarith [U_large hn]
  have he := pair_pow hv p
  rw [hw] at he
  have hd := U_trace hn he
  have hb : (w*v)^p=1 := by rw [mul_pow,hw,hd,plus_minus]
  have hm : w*v=1 := hp.strictMono_pow.injective (hb.trans (one_pow _).symm)
  obtain ⟨x,hx',ht⟩ := positive_norm_trace hv hu hm
  have hs : (dickson x p:ℝ)=2*A n := by rw [dickson_trace hm ht,hw,hd];ring
  have hh : (x-1)^p<38*X^2 := by
    have hk : ((x-1:ℕ):ℝ)<w := by
      rw [Nat.cast_sub (by omega)];push_cast
      linarith [(conjugate_bounds hv hu).2]
    have hi := hp.strictMono_pow hk
    simp only [hw] at hi
    exact_mod_cast hi.trans (U_size hn hx)
  refine ⟨x,hx',(curve_iff _ _ _).mpr (by exact_mod_cast hs),hh,?_⟩
  exact Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left (by omega : 2≤x-1) p).trans hh.le)

theorem all_powers (hn : n ∈ exceptions X) :
    n ∈ powers 2 X ∨ ∃ p : ℕ, p.Prime ∧ Odd p ∧ n ∈ powers p X ∧ p≤Nat.log 2 (38*X^2) := by
  obtain ⟨h,he⟩ := mem_filter.mp hn
  obtain ⟨p,hp,w,hw,_,hh⟩ := prime_reduction (mem_Icc.mp h).1 he
  have hb : n ∈ powers p X := mem_filter.mpr ⟨h,w,hw,hh⟩
  rcases eq_or_ne p 2 with rfl|hp'
  · exact Or.inl hb
  have ho := hp.odd_of_ne_two hp'
  obtain ⟨_,_,_,_,hc⟩ := odd_trace ho hb
  exact Or.inr ⟨p,hp,ho,hb,hc⟩

end
end SmallRoots
