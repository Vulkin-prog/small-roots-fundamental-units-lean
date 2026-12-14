module

public import SmallRoots.Abel

/-! # Comparison with the product over odd integers -/
open Filter
open scoped Topology
namespace SmallRoots
public section

theorem skip_even (n : ℕ) (h : 2≤n) :
    productTo (2*n)=productTo (2*n-1) := by
  have he := product_step (2*n-1)
  rw [Nat.sub_add_cancel (by omega)] at he
  have hh : ¬large (2*n) := by
    intro ht
    have := ht.1.eq_one_or_self_of_dvd 2 (dvd_mul_right _ _)
    omega
  rwa [ite_eq_right hh] at he

/-- A telescoping bound on each finite product, using only the odd integers. -/
theorem odd_product (k : ℕ) :
    (7/30:ℝ)*(2*k+5)/(2*k+3) ≤ productTo (2*k+3) := by
  induction k with
  | zero =>
    have he : primesTo 3=∅ := by ext;simp [primesTo,large];omega
    norm_num [productTo,he]
  | succ k ih =>
    rw [show 2*(k+1)+3=2*(k+2)+1 by omega,product_step,skip_even _ (by omega),
      show 2*(k+2)-1=2*k+3 by omega]
    push_cast
    have hp : (0:ℝ)≤1-4/(2*((k:ℝ)+2)+1)^2 := by
      rw [sub_nonneg,div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α:=ℝ) k]
    have hh := mul_le_mul_of_nonneg_right ih hp
    have hk : 7/30*(2*((k:ℝ)+1)+5)/(2*((k:ℝ)+1)+3) =
        7/30*(2*(k:ℝ)+5)/(2*(k:ℝ)+3)*(1-4/(2*((k:ℝ)+2)+1)^2) := by
      field_simp
      ring
    rw [hk]
    split
    · exact hh
    exact hh.trans (mul_le_of_le_one_right (product_nonneg _) (by
      exact sub_le_self _ (by positivity)))

/-- Every factor skipped at an odd composite improves the lower bound. -/
theorem density_odd_lower : (7/30:ℝ) ≤ density := by
  apply le_ciInf
  intro z
  apply le_trans _ (product_decreases (show z≤2*z+3 by omega))
  apply le_trans _ (odd_product z)
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- The excluded index in the squarefree sector has an explicit negative-norm square root. -/
theorem first_index :
    part (D 1)=2 ∧ sf (D 1)=10 ∧ U 1=(3+Real.sqrt 10)^2 := by
  have ht : part (D 1)=2 := (sector_iff (by decide : 0<1)).mpr (by change Squarefree 10; decide +kernel)
  have he : sf (D 1)=10 := sector_factor ht
  refine ⟨ht,he,?_⟩
  unfold U
  rw [ht,he]
  norm_num
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤10)]

end
end SmallRoots
