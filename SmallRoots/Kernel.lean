module

/- Adapted from split-quartic-moments-lean, QuarticMoments/Kernel.lean, by Brice Pouly.
   Apache-2.0, commit 9c94bd7d785602a849cf9ab56f88b62dda1c8982. See docs/reuse.json. -/

public import SmallRoots.Model
public import Mathlib.Data.Rat.Squarefree
import Mathlib.Tactic.Ring

/-! # Canonical square classes and their cancellation law -/

namespace SmallRoots
public section

variable {a b c d n : ℕ}

theorem split (n : ℕ) : part n ^ 2 * sf n = n :=
  (exists_sq_mul_squarefree n).choose_spec.choose_spec.1

theorem free (n : ℕ) : Squarefree (sf n) :=
  (exists_sq_mul_squarefree n).choose_spec.choose_spec.2

theorem positive (n : ℕ) : 0 < sf n := Nat.pos_of_ne_zero (free n).ne_zero

theorem part_pos (hn : 0 < n) : 0 < part n := by
  have hh := split n
  by_contra! h
  simp [Nat.eq_zero_of_le_zero h] at hh
  omega

theorem part_dvd (n : ℕ) : part n ∣ n :=
  ⟨part n * sf n,by rw [← mul_assoc,← sq,split]⟩

theorem sf_dvd (n : ℕ) : sf n ∣ n :=
  ⟨part n ^ 2,by rw [mul_comm,split]⟩

theorem part_le (hn : 0 < n) : part n ≤ n := Nat.le_of_dvd hn (part_dvd n)

theorem sf_le (hn : 0 < n) : sf n ≤ n := Nat.le_of_dvd hn (sf_dvd n)

theorem unique (hn : 0 < n) (hb : Squarefree b) (he : a^2*b=n) : sf n = b := by
  have h := Rat.sq_mul_squarefree_unique (Int.squarefree_natCast.mpr (free n))
      (Int.squarefree_natCast.mpr hb) (part n) a
      (by exact_mod_cast (part_pos hn).ne') (by exact_mod_cast (split n).trans he.symm)
  exact_mod_cast h

theorem mul_square (ha : 0 < a) (hb : 0 < b) : sf (a^2*b) = sf b := by
  apply unique (by positivity) (free b) (a:=a*part b)
  rw [mul_pow,mul_assoc,split]

theorem square_iff (hn : 0 < n) : IsSquare n ↔ sf n = 1 := by
  constructor
  · rintro ⟨x,rfl⟩
    exact unique hn squarefree_one (a:=x) (by ring)
  · intro h
    have hc := split n
    rw [h,mul_one] at hc
    exact hc ▸ IsSquare.sq (part n)

theorem sf_mul (ha : 0 < a) (hb : 0 < b) : sf (a*b) = sf (sf a * sf b) := by
  have he : a*b = (part a*part b)^2*(sf a * sf b) := by
    rw [mul_pow,mul_mul_mul_comm (part a^2) (part b^2),split,split]
  rw [he,mul_square (mul_pos (part_pos ha) (part_pos hb)) (mul_pos (positive a) (positive b))]

theorem direction (ha : 0 < a) (hb : 0 < b) :
    sf (a*b) = (sf a / (sf a).gcd (sf b)) * (sf b / (sf a).gcd (sf b)) := by
  rw [sf_mul ha hb]
  have hg := Nat.gcd_pos_of_pos_left (sf b) (positive a)
  apply unique (mul_pos (positive a) (positive b)) _ (a:=(sf a).gcd (sf b))
  · rw [sq,mul_mul_mul_comm _ _ (_ / _),Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  · exact Nat.squarefree_mul_iff.mpr ⟨Nat.coprime_div_gcd_div_gcd hg,
      Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) (free a),
      Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)) (free b)⟩

theorem direction_eq (ha : 0 < a) (hb : 0 < b) :
    (sf a).gcd (sf b) ^ 2 * sf (a*b) = sf a * sf b := by
  rw [direction ha hb,sq,mul_mul_mul_comm _ _ (_ / _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]

theorem square_pair (ha : 0 < a) (hb : 0 < b) :
    IsSquare (a*b) ↔ sf a = sf b := by
  rw [square_iff (mul_pos ha hb),sf_mul ha hb,← square_iff (mul_pos (positive a) (positive b))]
  constructor
  · intro h
    exact Nat.dvd_antisymm (Squarefree.dvd_of_isSquare_mul (free a) h)
      (Squarefree.dvd_of_isSquare_mul (free b) (by rwa [mul_comm]))
  · rintro h
    rw [h]
    exact IsSquare.mul_self _

theorem cancel (ha : 0 < a) (hb : 0 < b) : sf (sf (a*b) * sf a) = sf b := by
  rw [← sf_mul (mul_pos ha hb) ha,show a*b*a=a^2*b by ring,mul_square ha hb]

theorem cancel_right (ha : 0 < a) (hb : 0 < b) : sf (sf (a*b) * sf b) = sf a := by
  rw [mul_comm a b,cancel hb ha]

theorem squarefree_nonsquare (ha : Squarefree a) (hne : a ≠ 1) : ¬ IsSquare (a : ℚ) := by
  rw [Rat.isSquare_natCast_iff, square_iff (Nat.pos_of_ne_zero ha.ne_zero)]
  rwa [unique (Nat.pos_of_ne_zero ha.ne_zero) ha (a:=1) (by simp)]

end
end SmallRoots
