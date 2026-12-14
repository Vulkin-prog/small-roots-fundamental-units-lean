module

public import SmallRoots.Kernel
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.Tactic.LinearCombination

/-! # The ring of integers through its two real embeddings -/
open Polynomial
namespace SmallRoots
public section
variable {d n : ℕ} {u v w z : ℝ}

theorem integral_pair {x e : ℤ} (h : u+v=x) (hn : u*v=e) : IsIntegral ℤ u := by
  refine ⟨X^2-(C x*X-C e),monic_X_pow_sub ?_,?_⟩
  · apply lt_of_le_of_lt (degree_sub_le _ _)
    apply max_lt
    · refine lt_of_le_of_lt (degree_mul_le _ _) ?_
      refine lt_of_le_of_lt (add_le_add_left degree_C_le _) ?_
      norm_num
    exact lt_of_le_of_lt degree_C_le (by norm_num)
  rw [eval₂_sub,eval₂_X_pow,eval₂_sub,eval₂_mul,eval₂_C,eval₂_X,eval₂_C]
  change u^2 - ((x:ℝ)*u-e) = 0
  rw [← h,← hn];ring

theorem make_pair (hq : conjugates d u v) (ht : ∃ x : ℤ, u+v=x) (hn : u*v=1 ∨ u*v= -1) :
    unitPair d u v := by
  obtain ⟨x,hx⟩ := ht
  have he : ∃ e : ℤ, u*v=e := hn.elim (fun h => ⟨1,by simpa⟩) (fun h => ⟨-1,by simpa⟩)
  obtain ⟨e,he⟩ := he
  exact ⟨hq,integral_pair hx he,integral_pair ((add_comm _ _).trans hx) ((mul_comm _ _).trans he),hn⟩

theorem integral_trace (hu : unitPair d u v) : ∃ x : ℤ, u+v=x := by
  obtain ⟨⟨a,b,rfl,rfl⟩,h,h',_⟩ := hu
  have hq : IsIntegral ℤ (((a+a:ℚ):ℝ)) := by
    convert h.add h' using 1
    push_cast; ring
  obtain ⟨x,hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_ratCast_iff.mp hq)
  change (x:ℚ)=a+a at hx
  refine ⟨x,?_⟩
  have hs : (x:ℝ)=a+a := by exact_mod_cast hx
  rw [hs];ring

theorem pair_mul (ha : unitPair d u v) (hb : unitPair d w z) :
    unitPair d (u*w) (v*z) := by
  refine ⟨?_,ha.2.1.mul hb.2.1,ha.2.2.1.mul hb.2.2.1,?_⟩
  · obtain ⟨a,b,rfl,rfl⟩ := ha.1
    obtain ⟨c,e,rfl,rfl⟩ := hb.1
    refine ⟨a*c+d*b*e,a*e+b*c,?_,?_⟩ <;> push_cast <;>
      linear_combination (b:ℝ)*e * Real.sq_sqrt (Nat.cast_nonneg d)
  rw [mul_mul_mul_comm]
  rcases ha.2.2.2 with he|he <;> rcases hb.2.2.2 with hf|hf <;> norm_num [he,hf]

theorem pair_one (d : ℕ) : unitPair d 1 1 :=
  ⟨⟨1,0,by norm_num,by norm_num⟩,isIntegral_one,isIntegral_one,Or.inl (by simp)⟩

theorem pair_pow (ha : unitPair d u v) (n : ℕ) : unitPair d (u^n) (v^n) := by
  induction n with
  | zero => simpa using pair_one d
  | succ n ih => rw [pow_succ,pow_succ];exact pair_mul ih ha

theorem pair_neg (ha : unitPair d u v) : unitPair d (-u) (-v) := by
  refine ⟨?_,ha.2.1.neg,ha.2.2.1.neg,by simpa using ha.2.2.2⟩
  obtain ⟨a,b,rfl,rfl⟩ := ha.1
  exact ⟨-a,-b,by push_cast;ring,by push_cast;ring⟩

theorem pair_swap (ha : unitPair d u v) : unitPair d v u := by
  refine ⟨?_,ha.2.2.1,ha.2.1,by rw [mul_comm];exact ha.2.2.2⟩
  obtain ⟨a,b,rfl,rfl⟩ := ha.1
  exact ⟨a,-b,by push_cast;ring,by push_cast;ring⟩

theorem pair_inv (ha : unitPair d u v) : unitPair d u⁻¹ v⁻¹ := by
  rcases ha.2.2.2 with h|h
  · rw [inv_eq_of_mul_eq_one_right h,inv_eq_of_mul_eq_one_left h]
    exact pair_swap ha
  have he : u*(-v)=1 := by rw [mul_neg,h,neg_neg]
  have hf : v*(-u)=1 := by rw [mul_neg,mul_comm,h,neg_neg]
  rw [inv_eq_of_mul_eq_one_right he,inv_eq_of_mul_eq_one_right hf]
  exact pair_neg (pair_swap ha)

theorem unit_div (ha : fieldUnit d u) (hb : fieldUnit d v) : fieldUnit d (u/v) := by
  obtain ⟨w,hw⟩ := ha
  obtain ⟨z,hz⟩ := hb
  rw [div_eq_mul_inv]
  exact ⟨_,pair_mul hw (pair_inv hz)⟩

end
end SmallRoots
