module

public import SmallRoots.Distinguished

/-! # A two-sided integral trace test for square units -/
namespace SmallRoots
@[expose] public section

/-- The triangular number attached to the index. -/
def q (n : ℕ) := n*(n+1)/2

/-- The second factor in the decomposition of D divided by four. -/
def B (n : ℕ) := 9*q n+1

end
public section
variable {n x : ℕ}

theorem tri (n : ℕ) : 2*q n=n*(n+1) := Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one n)

theorem tri_pos (hn : 0<n) : 0<q n := by nlinarith [tri n]

theorem tri_coord (n : ℕ) : A n=18*q n+1 := by unfold A;nlinarith [tri n]

theorem factor (n : ℕ) : D n=4*(q n*B n) := by
  unfold D B
  rw [show (3*n+1)*(3*n+2)=9*(n*(n+1))+2 by ring,← tri]
  ring

theorem square_trace (hn : 0<n)
    (h : ∃ w, fieldUnit (sf (D n)) w ∧ w^2=U n) :
    ∃ x : ℕ, x^2=2*A n+2 ∨ x^2+2=2*A n := by
  obtain ⟨w,⟨v,hv⟩,hw⟩ := h
  obtain ⟨a,ha⟩ := integral_trace hv
  have he := pair_pow hv 2
  rw [hw] at he
  have hh := U_trace hn he
  have hx : (a.natAbs:ℝ)^2=(w+v)^2 := by
    rw [ha,← Int.cast_natCast (R:=ℝ),Int.natCast_natAbs,Int.cast_abs,sq_abs]
  refine ⟨a.natAbs,?_⟩
  rcases hv.2.2.2 with he|he
  · left;exact_mod_cast (show (a.natAbs:ℝ)^2=2*A n+2 by nlinarith)
  right;exact_mod_cast (show (a.natAbs:ℝ)^2+2=2*A n by nlinarith)

/-- Reconstruct the two conjugate square roots from the trace x
and norm e. No divisibility of either coordinate by two is assumed. -/
theorem square_from_trace {e : ℤ} (hx : 0<x) (he : e=1 ∨ e= -1)
    (h : (x:ℝ)^2=2*A n+2*(e:ℝ)) :
    ∃ w, fieldUnit (sf (D n)) w ∧ w^2=U n := by
  let v : ℝ := 2*A n-U n
  let a := (U n+(e:ℝ))/x
  let b := (v+(e:ℝ))/x
  have hn : U n*v=1 := plus_minus n
  have ht : U n+v=2*A n := by unfold v;ring
  have hx' : (x:ℝ)≠0 := by positivity
  have he' : (e:ℝ)=1 ∨ (e:ℝ)= -1 := by exact_mod_cast he
  have hq : conjugates (sf (D n)) a b := by
    obtain ⟨r,s,hu,hv⟩ := (U_pair n).1
    refine ⟨(r+e)/x,s/x,?_,?_⟩
    · unfold a;push_cast;rw [hu];ring
    unfold b v;push_cast;rw [hv];ring
  have hs : a+b=(x:ℝ) := by unfold a b;field_simp;linarith
  have hp : a*b=e := by
    unfold a b
    rw [div_mul_div_comm,div_eq_iff (by positivity),← sq,h]
    rcases he' with he'|he' <;> rw [he'] <;> nlinarith
  refine ⟨a,⟨b,make_pair hq ⟨x,by push_cast;exact hs⟩ (by rw [hp];exact he')⟩,?_⟩
  have hh : a*(a+b)=U n+e := by rw [hs];unfold a;field_simp
  nlinarith

theorem remove_square_factor {a b : ℕ} (ha : 0<a) (hb : 0<b) (h : x^2=a^2*b) :
    IsSquare b := by
  apply (square_iff hb).mpr
  rw [← mul_square ha hb,← h]
  exact (square_iff (show 0<x^2 by rw [h];positivity)).mp (IsSquare.sq _)

/-- Test for squareness in the full unit group via two integer squares. -/
theorem square_test (hn : 0<n) :
    (∃ w, fieldUnit (sf (D n)) w ∧ w^2=U n) ↔ IsSquare (q n) ∨ IsSquare (B n) := by
  have ht := tri_coord n
  constructor
  · intro h
    obtain ⟨x,hx|hx⟩ := square_trace hn h
    · right
      exact remove_square_factor (by decide : 0<2) (by unfold B;positivity)
        (show x^2=2^2*B n by unfold B;omega)
    left
    exact remove_square_factor (by decide : 0<6) (tri_pos hn) (show x^2=6^2*q n by omega)
  rintro (⟨z,hz⟩|⟨z,hz⟩)
  · have hp := tri_pos hn
    have hx : 0<z := by by_contra! h;simp [Nat.eq_zero_of_le_zero h] at hz;omega
    refine square_from_trace (by positivity : 0<6*z) (Or.inr rfl : (-1:ℤ)=1 ∨ -1= -1) ?_
    rw [ht,hz]
    push_cast;ring
  have hp : 0<B n := by unfold B; positivity
  have hx : 0<z := by by_contra! h;simp [Nat.eq_zero_of_le_zero h] at hz;omega
  refine square_from_trace (by positivity : 0<2*z) (Or.inl rfl : (1:ℤ)=1 ∨ 1= -1) ?_
  push_cast
  have he : (2*z)^2=2*A n+2 := by unfold B at hz;nlinarith
  simpa using (show (2*(z:ℝ))^2=2*A n+2 by exact_mod_cast he)

end
end SmallRoots
