module

public import SmallRoots.SquareTrace

/-! # Explicit logarithmic bounds for the even powers -/
open Finset
open scoped Classical
namespace SmallRoots
@[expose] public section

/-- Iteration by three plus the square root of eight, starting at index zero. -/
def chain : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | j+1 => (3*(chain j).1 + 4*(chain j).2 + 1, 2*(chain j).1 + 3*(chain j).2 + 1)

end
public section
variable {n m X : ℕ}

theorem chain_strict : StrictMono (fun j => (chain j).1) := by
  apply strictMono_nat_of_lt_succ
  intro i
  simp only [chain];omega

theorem chain_identity (i : ℕ) : (chain i).1*((chain i).1+1)=2*(chain i).2^2 := by
  induction i with
  | zero => simp [chain]
  | succ k ih =>
    simp only [chain]
    nlinarith

theorem chain_size (i : ℕ) : 2*(chain i).1+1 ≤ 6^i := by
  induction i with
  | zero => simp [chain]
  | succ k ih =>
    have hh : 8*(chain k).2 < 6*(chain k).1+3 := by
      apply lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _)
      nlinarith [chain_identity k]
    rw [pow_succ]
    simp only [chain];omega

theorem square_lower (X : ℕ) : Nat.log 6 (2*X+1) ≤ #(powers 2 X) := by
  let V := Icc 1 (Nat.log 6 (2*X+1))
  have hh : #V=Nat.log 6 (2*X+1) := by simp [V]
  rw [← hh]
  refine card_le_card_of_injOn (fun i => (chain i).1) ?_ chain_strict.injective.injOn
  intro i hi
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  have hp := chain_strict (show 0 < i from hl)
  simp only [chain] at hp
  have hq := (chain_size i).trans ((Nat.pow_le_pow_right (by decide : 0<6) hu).trans
    (Nat.pow_log_le_self _ (by omega)))
  change (chain i).1 ∈ powers 2 X
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,by omega⟩,(square_test hp).mpr (Or.inl ?_)⟩
  rw [q,chain_identity,Nat.mul_div_cancel_left _ (by decide)]
  exact IsSquare.sq _

theorem pell_five {x y u v : ℕ} (h : x^2=8*u^2+1) (h' : y^2=8*v^2+1)
    (hx : 3≤x) (hlt : x<y) : 5*x<y := by
  obtain ⟨r,z,hr,hz,_,he,hp⟩ := pell_gap (by decide) h h' hlt
  have hr' : 3≤r := by nlinarith
  have hh : 2*x<8*u*z := by
    apply lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _)
    rw [show (8*u*z)^2=8*z^2*(8*u^2) by ring,mul_pow]
    nlinarith [Nat.mul_le_mul_right (8*u^2) (by nlinarith : 8≤8*z^2)]
  nlinarith

theorem square_spacing (hn : 0<n) (hlt : n<m)
    (h : IsSquare (q n) ∧ IsSquare (q m) ∨ IsSquare (B n) ∧ IsSquare (B m)) : 5*n<m := by
  have he (a : ℕ) : (2*a+1)^2=8*q a+1 := by nlinarith [tri a]
  have hf (a : ℕ) : (3*(2*a+1))^2=8*B a+1 := by unfold B;nlinarith [he a]
  rcases h with ⟨⟨u,hu⟩,⟨v,hv⟩⟩|⟨⟨u,hu⟩,⟨v,hv⟩⟩
  · have := pell_five (u:=u) (v:=v) (x:=2*n+1) (y:=2*m+1)
      (by rw [he,hu,sq]) (by rw [he,hv,sq]) (by omega) (by omega)
    omega
  have := pell_five (u:=u) (v:=v) (x:=3*(2*n+1)) (y:=3*(2*m+1))
    (by rw [hf,hu,sq]) (by rw [hf,hv,sq]) (by omega) (by omega)
  omega

theorem separated_count (S : Finset ℕ) (h : ∀ a ∈ S, 1≤a ∧ a≤X)
    (hs : ∀ a ∈ S, ∀ b ∈ S, a<b → 5*a<b) :
    #S ≤ Nat.log 5 X+1 := by
  have ht (a) (ha : a ∈ S) (b) (hb : b ∈ S) (hh : a<b) : Nat.log 5 a < Nat.log 5 b := by
    apply Nat.le_log_of_pow_le (x:=Nat.log 5 a + 1) (by decide : 1<5)
    rw [pow_succ,mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 5 (Nat.ne_of_gt (h a ha).1))).trans (hs _ ha _ hb hh).le
  refine count_image (T:=range (Nat.log 5 X+1)) (Nat.log 5)
    (fun a ha => mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (h a ha).2))) ?_
    (card_range _).le
  intro a ha b hb he
  exact le_antisymm (le_of_not_gt (fun hl => (ht _ hb _ ha hl).ne he.symm))
    (le_of_not_gt (fun hl => (ht _ ha _ hb hl).ne he))

theorem square_upper (X : ℕ) : #(powers 2 X) ≤ 2*(Nat.log 5 X+1) := by
  rw [two_mul]
  apply count_cases (fun n => IsSquare (q n))
  · intro S h
    apply separated_count S (fun a ha => mem_Icc.mp (mem_filter.mp (h a ha).1).1)
    intro a ha b hb he
    exact square_spacing (mem_Icc.mp (mem_filter.mp (h a ha).1).1).1 he
      (Or.inl ⟨(h a ha).2,(h b hb).2⟩)
  intro S h
  have hb (a) (ha : a ∈ S) : IsSquare (B a) := by
    obtain ⟨h,h'⟩ := h a ha
    obtain ⟨hm,he⟩ := mem_filter.mp h
    exact ((square_test (mem_Icc.mp hm).1).mp he).resolve_left h'
  apply separated_count S (fun a ha => mem_Icc.mp (mem_filter.mp (h a ha).1).1)
  intro a ha b hb' he
  exact square_spacing (mem_Icc.mp (mem_filter.mp (h a ha).1).1).1 he
    (Or.inr ⟨hb a ha,hb b hb'⟩)

theorem squares_exceptional (X : ℕ) : powers 2 X ⊆ exceptions X := by
  intro n hn
  obtain ⟨h,w,⟨v,hv⟩,he⟩ := mem_filter.mp hn
  have hp := U_large (mem_Icc.mp h).1
  refine mem_filter.mpr ⟨h,(nonfundamental (mem_Icc.mp h).1).mpr ?_⟩
  rcases le_total 0 w with h'|h'
  · exact ⟨w,⟨v,hv⟩,by nlinarith,2,le_rfl,he⟩
  exact ⟨-w,⟨_,pair_neg hv⟩,by nlinarith,2,le_rfl,by rw [neg_sq,he]⟩

theorem exception_lower (X : ℕ) : Nat.log 6 (2*X+1) ≤ #(exceptions X) :=
  (square_lower X).trans (card_le_card (squares_exceptional X))

end
end SmallRoots
