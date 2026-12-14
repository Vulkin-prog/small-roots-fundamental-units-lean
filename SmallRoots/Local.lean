module

public import SmallRoots.Radicand
public import SmallRoots.Tail
import Mathlib.Tactic.IntervalCases

/-! # Local obstructions to the minimal-square sector -/
open Finset
open scoped Classical
namespace SmallRoots
public section
variable {n p : ℕ}

theorem split_square {a b : ℕ} (hp : p.Prime)
    (h : ¬(p∣a ∧ p∣b)) (hd : p^2∣a*b) : p^2∣a ∨ p^2∣b := by
  by_cases ha : p∣a
  · have hb := hp.coprime_iff_not_dvd.mpr (fun hb => h ⟨ha,hb⟩)
    exact Or.inl ((hb.pow_left _).dvd_of_dvd_mul_right hd)
  exact Or.inr (((hp.coprime_iff_not_dvd.mpr ha).pow_left _).dvd_of_dvd_mul_left hd)

theorem one_column (hp : p.Prime) (hl : 5≤p) (hd : p^2∣D n) :
    p^2∣n ∨ p^2∣n+1 ∨ p^2∣3*n+1 ∨ p^2∣3*n+2 := by
  have hh : ¬(p∣n*(n+1) ∧ p∣(3*n+1)*(3*n+2)) := by
    simp only [hp.dvd_mul]
    rintro ⟨ha|ha,hb|hb⟩
    · have h := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right ha 3)).mpr hb
      exact hp.not_dvd_one h
    · have h := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right ha 3)).mpr hb
      have := Nat.le_of_dvd (by decide : 0<2) h;omega
    · have h := Nat.dvd_sub (dvd_mul_of_dvd_right ha 3) hb
      rw [show 3*(n+1)-(3*n+1)=2 by omega] at h
      have := Nat.le_of_dvd (by decide : 0<2) h;omega
    have h := Nat.dvd_sub (dvd_mul_of_dvd_right ha 3) hb
    rw [show 3*(n+1)-(3*n+2)=1 by omega] at h
    exact hp.not_dvd_one h
  have he (m : ℕ) : ¬(p∣m ∧ p∣m+1) :=
    fun h => hp.not_dvd_one ((Nat.dvd_add_iff_right h.1).mpr h.2)
  rcases split_square hp hh hd with h|h
  · exact (split_square hp (he n) h).imp_right Or.inl
  exact Or.inr (Or.inr (split_square hp (he (3*n+1)) h))

theorem local_reduce (n a : ℕ) : D n ≡ D (n%a) [MOD a] := by
  have hh : n≡n%a [MOD a] := by simp [Nat.ModEq]
  exact (hh.mul (hh.add_right 1)).mul (((hh.mul_left 3).add_right 1).mul
    ((hh.mul_left 3).add_right 2))

theorem at_two (n : ℕ) : ¬16∣D n ↔ n%8=1 ∨ n%8=3 ∨ n%8=4 ∨ n%8=6 := by
  rw [Nat.dvd_iff_mod_eq_zero,show D n%16=D (n%16)%16 from local_reduce _ _,
    show n%8=n%16%8 by omega]
  have h := Nat.mod_lt n (by decide : 0<16)
  generalize n%16=a at *
  interval_cases a <;> decide

theorem at_three (n : ℕ) : 9∣D n ↔ n%9=0 ∨ n%9=8 := by
  rw [Nat.dvd_iff_mod_eq_zero,show D n%9=D (n%9)%9 from local_reduce _ _]
  have h := Nat.mod_lt n (by decide : 0<9)
  generalize n%9=a at *
  interval_cases a <;> decide

end
end SmallRoots
