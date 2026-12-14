module

public import SmallRoots.Units
public import SmallRoots.Quartic

/-! # The specific unit and all conjugate traces -/
namespace SmallRoots
public section
variable {n m : ℕ} {u v : ℝ}

theorem U_form (n : ℕ) :
    U n = A n + 3*part (D n)*Real.sqrt (sf (D n)) := rfl

theorem norm_identity (n : ℕ) :
    (A n:ℝ)^2=9*(part (D n):ℝ)^2*(sf (D n):ℝ)+1 := by
  exact_mod_cast (show A n ^ 2 = 9*part (D n)^2*sf (D n)+1 by
    rw [mul_assoc,split,coordinate])

theorem plus_minus (n : ℕ) : U n * (2*A n-U n)=1 := by
  rw [U_form]
  linear_combination norm_identity n -
    9*(part (D n):ℝ)^2 * Real.sq_sqrt (Nat.cast_nonneg (sf (D n)))

theorem U_pair (n : ℕ) : unitPair (sf (D n)) (U n) (2*A n-U n) := by
  refine make_pair ?_ ⟨2*(A n:ℤ),by push_cast;ring⟩ (Or.inl (plus_minus n))
  rw [U_form]
  exact ⟨A n,3*part (D n),by push_cast;rfl,by push_cast;ring⟩

theorem A_large (hn : 0<n) : 19≤A n := by unfold A;nlinarith

theorem U_large (hn : 0<n) : 2<U n := by
  rw [U_form]
  have hx : (19:ℝ)≤A n := by exact_mod_cast A_large hn
  linarith [show (0:ℝ)≤3*part (D n)*Real.sqrt (sf (D n)) by positivity]

theorem U_bounds (hn : 0<n) : 2*A n-1<U n ∧ U n < 2*(A n:ℝ) := by
  have hh := U_large hn
  have he := plus_minus n
  constructor <;> nlinarith

theorem field_large (hn : 0<n) : 1<sf (D n) := by
  have hh := positive (D n)
  have he := D_not_square hn
  omega

theorem U_field (n : ℕ) : fieldUnit (sf (D n)) (U n) := ⟨_,U_pair n⟩

theorem U_trace (hn : 0<n) (ha : unitPair (sf (D n)) (U n) v) :
    v = 2*A n-U n := by
  have he := plus_minus n
  have hh := U_large hn
  rcases ha.2.2.2 with h|h
  · exact mul_left_cancel₀ (by linarith : U n ≠ 0) (h.trans he.symm)
  obtain ⟨x,_,hx⟩ := trace_pos ha (by linarith)
  have ht : (x:ℝ)<2*A n := by nlinarith
  have hl : 2*A n<(x:ℝ)+1 := by nlinarith
  have hp : x<2*A n := by exact_mod_cast ht
  have hq : 2*A n<x+1 := by exact_mod_cast hl
  omega

theorem U_strict (hn : 0<n) (h : n<m) : U n<U m := by
  have ha : A n + 1 ≤ A m := by unfold A;nlinarith
  have he : (A n:ℝ)+1 ≤ A m := by exact_mod_cast ha
  linarith [(U_bounds hn).2,(U_bounds (hn.trans h)).1]

theorem U_eq_trace (hn : 0<n) (hu : 1<u) (hm : u*v=1) (ht : u+v=2*A n) :
    u=U n := by
  have hp := U_large hn
  have he := plus_minus n
  have hf : (u-U n)*(u-(2*A n-U n)) = 0 := by
    linear_combination u*ht - hm + he
  rcases mul_eq_zero.mp hf with h|h
  · exact sub_eq_zero.mp h
  linarith [(U_bounds hn).1]

theorem nonfundamental (hn : 0<n) :
    ¬ fundamental (sf (D n)) (U n) ↔
      ∃ w, fieldUnit (sf (D n)) w ∧ 1<w ∧ ∃ k : ℕ, 2≤k ∧ w^k=U n :=
  proper_iff (U_field n) (by linarith [U_large hn])

theorem prime_reduction (hn : 0<n) (he : ¬fundamental (sf (D n)) (U n)) :
    ∃ p : ℕ, p.Prime ∧ ∃ w, fieldUnit (sf (D n)) w ∧ 1<w ∧ w^p=U n := by
  obtain ⟨w,hw,hu,k,hk,h⟩ := (nonfundamental hn).mp he
  obtain ⟨p,hp,j,rfl⟩ := Nat.exists_prime_and_dvd (by omega : k≠1)
  have hj : j≠0 := by rintro rfl;simp at hk
  exact ⟨p,hp,w^j,unit_pow hw _,one_lt_pow₀ hu hj,by rw [← pow_mul,mul_comm,h]⟩

end
end SmallRoots
