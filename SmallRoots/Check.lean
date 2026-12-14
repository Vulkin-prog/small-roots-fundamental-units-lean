module

public import SmallRoots.Cubes
public import SmallRoots.Chain

/-! # Kernel-checkable tests for the finite odd-power search -/
open Finset
open scoped Classical
namespace SmallRoots
@[expose] public section

/-- Two consecutive Dickson values, computed with one recursive call. -/
def fast (x : ℤ) : ℕ → ℤ × ℤ
  | 0 => (2,x)
  | j+1 => let a := fast x j
           (a.2,x*a.2-a.1)

/-- Check one x. A positive hit must give one of the recorded values of the trace ordinate. -/
def good (p x : ℕ) :=
  let v := (2*(fast x p).1+5).toNat
  let y := v.sqrt
  y%6 != 3 || y*y != v || y == 15 || y == 51

/-- Verify a half-open interval of consecutive x. -/
def scan (p lo : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => good p (lo+k) && scan p lo k

end
public section
variable {p n x k lo : ℕ}

theorem fast_eq (x : ℤ) (p : ℕ) : fast x p=(dickson x p,dickson x (p+1)) := by
  induction p with
  | zero => rfl
  | succ p ih => simp only [fast,ih,dickson]

theorem good_sound (h : good p x = true) (hc : curve p n x) : n=2 ∨ n=8 := by
  have he : (2*(fast x p).1+5).toNat=(6*n+3)^2 := by
    rw [fast_eq]
    change (2*dickson x p+5).toNat=_
    rw [← hc,← Nat.cast_pow,Int.toNat_natCast]
  unfold good at h
  simp only [he,Nat.sqrt_eq',Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at h
  rw [← sq] at h
  omega

theorem scan_sound (hh : scan p lo k=true) (hl : lo≤x) (hu : x<lo+k) : good p x=true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [scan,Bool.and_eq_true] at hh
    rcases eq_or_ne x (lo+k) with rfl|he
    · exact hh.1
    exact ih hh.2 (by omega)

end
end SmallRoots
