module

public import SmallRoots.OddTrace

/-! # Exact recovery of the odd-power root in the original field -/
open Finset
open scoped Classical
namespace SmallRoots
public section
variable {n X p x : ℕ} {u v : ℝ}

theorem rational_linear (h : u*v=1) (ht : u+v=x) (j : ℕ) :
    ∃ a b : ℚ, u^j=a+b*u ∧ v^j=a+b*v := by
  induction j with
  | zero => exact ⟨1,0,by norm_num,by norm_num⟩
  | succ j ih =>
    obtain ⟨a,b,ha,hb⟩ := ih
    refine ⟨-b,a+b*x,?_,?_⟩
    · rw [pow_succ,ha];push_cast;rw [←ht]
      linear_combination -(b:ℝ)*h
    rw [pow_succ,hb];push_cast;rw [←ht]
    linear_combination -(b:ℝ)*h

theorem conjugates_of_power (hn : 0<n) (h : u*v=1) (ht : u+v=x)
    (hu : u^p=U n) (hv : v^p=2*A n-U n) : conjugates (sf (D n)) u v := by
  obtain ⟨a,b,ha,hb⟩ := rational_linear h ht p
  have he : (b:ℝ) ≠ 0 := by
    intro he
    rw [he,zero_mul,add_zero] at ha hb
    linarith [(U_bounds hn).1,A_large hn,U_large hn]
  obtain ⟨r,s,hr,hs⟩ := (U_pair n).1
  refine ⟨(r-a)/b,s/b,?_,?_⟩ <;> push_cast <;> field_simp <;> linarith

theorem real_pair (hx : 3≤x) :
    ∃ u v : ℝ, 1<u ∧ u*v=1 ∧ u+v=x := by
  have ht : (3:ℝ)≤x := by exact_mod_cast hx
  let z := Real.sqrt ((x:ℝ)^2-4)
  have he : z^2=(x:ℝ)^2-4 := Real.sq_sqrt (by nlinarith)
  have hz : 0≤z := Real.sqrt_nonneg _
  exact ⟨(x+z)/2,(x-z)/2,by linarith,by nlinarith,by ring⟩

/-- The trace equation alone suffices. The two real roots of the
quadratic lie in the right field by a rational linear recurrence. -/
theorem curve_power (hn : 0<n) (hp : 0<p) (hx : 3≤x) (he : curve p n x) :
    ∃ u, fieldUnit (sf (D n)) u ∧ u^p=U n := by
  obtain ⟨u,v,hu,h,ht⟩ := real_pair hx
  have hc : u^p + v^p = 2*A n := by
    rw [← dickson_trace h ht,(curve_iff _ _ _).mp he]
    push_cast;rfl
  have hw := U_eq_trace hn (one_lt_pow₀ hu hp.ne') (by rw [← mul_pow,h,one_pow]) hc
  have hz : v^p=2*A n-U n := by linarith
  exact ⟨u,⟨v,make_pair (conjugates_of_power hn h ht hw hz)
    ⟨x,by push_cast;exact ht⟩ (Or.inl h)⟩,hw⟩

/-- Complete decision criterion for every odd exponent. -/
theorem odd_iff (hp : Odd p) :
    n ∈ powers p X ↔ 1≤n ∧ n≤X ∧ ∃ x : ℕ, 3≤x ∧ curve p n x := by
  constructor
  · intro hn
    obtain ⟨h,h'⟩ := mem_Icc.mp (mem_filter.mp hn).1
    obtain ⟨x,hx,he,_⟩ := odd_trace hp hn
    exact ⟨h,h',x,hx,he⟩
  rintro ⟨h,h',x,hx,he⟩
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h,h'⟩,curve_power h (by obtain ⟨i,rfl⟩ := hp;omega) hx he⟩

end
end SmallRoots
