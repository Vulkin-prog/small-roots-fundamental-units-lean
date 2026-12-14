module

/- Adapted from simultaneous-quadratic-probes-lean, QuadraticProbes/Quartic.lean, by Brice Pouly.
   Apache-2.0, commit 73de9d28d736002e6560cd836cd8ffcb15e0c291. See docs/reuse.json. -/

public import SmallRoots.Growth

/-! # The stronger spacing in the companion paper on fundamental units -/
open Finset
namespace SmallRoots
@[expose] public section
variable {n m : ℕ}

/-- The first coordinate of the distinguished norm-one solution. -/
def A (n : ℕ) := 9*n*(n+1)+1

theorem D_pos (hn : 0 < n) : 0 < D n := by unfold D;positivity

theorem coordinate (n : ℕ) : A n ^2 = 9*D n+1 := by
  unfold A D
  ring

theorem A_residue (n : ℕ) : ∃ t, A n=18*t+1 := by
  obtain ⟨t,ht⟩ := Nat.even_mul_succ_self n
  exact ⟨t,by unfold A;rw [mul_assoc,ht];ring⟩

theorem even_part (hn : 0 < n) : 2 ∣ part (D n) := by
  obtain ⟨t,ht⟩ := Nat.even_mul_succ_self n
  have he : D n = 2^2*(t*(9*t+1)) := by
    unfold D
    rw [show (3*n+1)*(3*n+2)=9*(n*(n+1))+2 by ring,ht]
    ring
  have hp := D_pos hn
  rw [he] at hp ⊢
  let k := t*(9*t+1)
  have hk : 0 < k := Nat.pos_of_mul_pos_left hp
  have h : part (2^2*k)=2*part k := by
    apply Nat.pow_left_injective (by decide : 2 ≠ 0)
    apply Nat.mul_right_cancel (positive k)
    calc
      _ = 2^2*k := by rw [← mul_square (by decide : 0<2) hk,split]
      _ = _ := by dsimp only;rw [mul_pow,mul_assoc,split]
  exact ⟨_,h⟩

theorem D_not_square (hn : 0<n) : sf (D n) ≠ 1 := by
  intro he
  have hh := split (D n)
  rw [he,mul_one] at hh
  have hz : A n ^2 = (3*part (D n))^2+1 := by rw [mul_pow,hh,coordinate];norm_num
  have hp := part_pos (D_pos hn)
  have hlt : 3*part (D n) < A n := by
    apply lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _)
    omega
  nlinarith

theorem coord_growth {x y d u z r : ℕ} (h : x^2=d*u^2+1)
    (hy : y=x*r+d*u*z) (hr : 19 ≤ r) (hx : 19 ≤ x) (hz : r^2=d*z^2+1) :
    37*x < y := by
  have hh : 360 ≤ d*z^2 := by nlinarith
  have he : (d*u*z)^2=d*z^2*(d*u^2) := by ring
  have h₁ : 18*x < d*u*z := by
    apply lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _)
    rw [he,mul_pow]
    nlinarith [Nat.mul_le_mul_right (d*u^2) hh]
  have := Nat.mul_le_mul_left x hr
  omega

/-- Distinct origins on the same quartic kernel are separated by a factor
greater than six. The proof uses the integral quotient modulo eighteen. -/
theorem quartic_gap (hn : 0<n) (hlt : n<m) (hs : sf (D n)=sf (D m)) :
    6*n < m := by
  have ha : A n < A m := by unfold A;nlinarith
  obtain ⟨r,z,hr,_,he,hy,hz⟩ := class_gap (by decide) (coordinate n) (coordinate m) ha hs
  have hr' : 19 ≤ r := by
    obtain ⟨a,ha⟩ := A_residue n
    obtain ⟨b,hb⟩ := A_residue m
    obtain ⟨u,hu⟩ := even_part hn
    rw [ha,hb,hu,show (18*a+1)*(18*b+1)=18*(18*a*b+a+b)+1 by ring,
      show 9*sf (D n)*(2*u)*part (D m)=18*(sf (D n)*u*part (D m)) by ring] at he
    omega
  have hx : 19 ≤ A n := by unfold A;nlinarith
  have hh := coord_growth (d:=9*sf (D n)) (u:=part (D n))
    (by rw [mul_assoc,mul_comm (sf _),split,coordinate]) hy hr' hx hz
  by_contra! hle
  have := Nat.pow_le_pow_left hle 2
  unfold A at hh
  nlinarith

theorem origin_bounds {X : ℕ} (hn : n ∈ origins X) : 0 < n ∧ X ≤ n ∧ n < 2*X := by
  obtain ⟨hl,hh⟩ := mem_Ico.mp hn
  exact ⟨by omega,hl,hh⟩

theorem quartic_inj (X : ℕ) : Set.InjOn (fun n => sf (D n)) (origins X : Set ℕ) := by
  intro n hn m hm he
  obtain ⟨hn₀,hn₁,hn₂⟩ := origin_bounds hn
  obtain ⟨hm₀,hm₁,hm₂⟩ := origin_bounds hm
  rcases lt_trichotomy n m with h|h|h
  · have := quartic_gap hn₀ h he
    omega
  · exact h
  have := quartic_gap hm₀ h he.symm
  omega

end
end SmallRoots
