module

/- Adapted from simultaneous-quadratic-probes-lean, QuadraticProbes/Growth.lean, by Brice Pouly.
   Apache-2.0, commit 73de9d28d736002e6560cd836cd8ffcb15e0c291. See docs/reuse.json. -/

public import SmallRoots.Counting
import Mathlib.Tactic.LinearCombination

/-! # A norm-one separation argument using integer arithmetic only -/
namespace SmallRoots
public section
variable {x y d u v a b c : ℕ}

theorem pell_gap (hd : 0 < d) (hx : x^2=d*u^2+1)
    (hy : y^2=d*v^2+1) (hlt : x < y) :
    ∃ r z : ℕ, 1 < r ∧ 0 < z ∧ r+d*u*v=x*y ∧ y=x*r+d*u*z ∧ r^2=d*z^2+1 := by
  have huv : u < v := by
    by_contra! h
    have := Nat.mul_le_mul_left d (Nat.pow_le_pow_left h 2)
    nlinarith
  have hyv : v < y := by nlinarith [Nat.le_mul_of_pos_left (v^2) hd]
  have h₁ : y*u < x*v := by
    apply lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _)
    rw [mul_pow,mul_pow,hx,hy]
    nlinarith
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le h₁.le
  have hz' : 0 < z := by omega
  have he : x*y*v=d*u*v*v+(y*z+u) := by
    linear_combination y*hz + u*hy
  have h₂ : d*u*v < x*y := by
    by_contra! h
    have hh := Nat.mul_le_mul_right v h
    have := Nat.le_mul_of_pos_right y hz'
    omega
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h₂.le
  have hr' : 1 < r := by
    rw [hr,add_mul] at he
    have := Nat.le_mul_of_pos_right y hz'
    by_contra! h
    have := Nat.mul_le_mul_right v h
    rw [one_mul] at this
    omega
  refine ⟨r,z,hr',hz',by omega,?_,?_⟩
  · zify at hx hz hr ⊢
    linear_combination x*hr + d*u*hz - y*hx
  · zify at hx hy hz hr ⊢
    linear_combination -(x*y-d*u*v+r)*hr + d*(x*v-y*u+z)*hz +
      (y^2-d*v^2)*hx + hy

theorem class_gap (hc : 0 < c)
    (hx : x^2=c*a+1) (hy : y^2=c*b+1) (hlt : x < y)
    (he : sf a=sf b) :
    ∃ r z : ℕ, 1 < r ∧ 0 < z ∧ r+c*sf a*part a*part b=x*y ∧
      y=x*r+c*sf a*part a*z ∧ r^2=c*sf a*z^2+1 := by
  have hu : x^2=c*sf a*part a^2+1 := by
    rw [mul_assoc,mul_comm (sf _),split,hx]
  have hv : y^2=c*sf a*part b^2+1 := by
    rw [he,mul_assoc,mul_comm (sf _),split,hy]
  exact pell_gap (mul_pos hc (positive a)) hu hv hlt

theorem twice (hc : 0 < c) (ha : 0 < a)
    (hx : x^2=c*a+1) (hy : y^2=c*b+1) (hlt : x < y)
    (he : sf a=sf b) : 2*x < y := by
  obtain ⟨r,z,hr,hz,_,he',_⟩ := class_gap hc hx hy hlt he
  have hp := mul_pos (mul_pos (mul_pos hc (positive a)) (part_pos ha)) hz
  have := Nat.mul_le_mul_left x (show 2 ≤ r from hr)
  rw [mul_comm 2]
  omega

end
end SmallRoots
