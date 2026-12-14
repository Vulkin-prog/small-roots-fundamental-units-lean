module

public import SmallRoots.Product
/-! # Positivity of the product and natural density of the sector -/
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace SmallRoots
@[expose] public section

/-- Limit of the finite products, equivalently their infimum. -/
def density : ℝ := ⨅ z : ℕ, productTo z

/-- Number of indices in the sector up to and including X. -/
def sector (X : ℕ) := #{n ∈ Icc 1 X | part (D n)=2}

end
public section

theorem product_step (z : ℕ) :
    productTo (z+1) = if large (z+1) then productTo z*(1-4/((z:ℝ)+1)^2) else productTo z := by
  have hh : z+1∉primesTo z := by simp [primesTo]
  have he : primesTo (z+1)=if large (z+1) then insert (z+1) (primesTo z) else primesTo z :=
    by unfold primesTo; rw [range_add_one,filter_insert]
  unfold productTo
  rw [he]
  split
  · rw [prod_insert hh];push_cast;ring
  rfl

theorem product_nonneg (z : ℕ) : 0 ≤ productTo z := by
  rw [← density_product]
  positivity

theorem product_decreases : Antitone productTo := by
  apply antitone_nat_of_succ_le
  intro z
  rw [product_step]
  split
  · exact mul_le_of_le_one_right (product_nonneg z) (by exact sub_le_self _ (by positivity))
  exact le_rfl

theorem product_initial : productTo 0=7/18 := by
  have he : primesTo 0=∅ := by ext;simp [primesTo,large];omega
  simp [productTo,he]

theorem product_lower (z : ℕ) (hz : 5≤z) :
    (7/18:ℝ)*(1/25+4/z)≤productTo z := by
  induction z,hz using Nat.le_induction with
  | base =>
    have hh : primesTo 5={5} := by
      ext n
      simp only [primesTo,mem_filter,mem_range,large,mem_singleton]
      have h : Nat.Prime 5 := by decide
      constructor
      · intro h';omega
      rintro rfl;decide
    unfold productTo;rw [hh,prod_singleton]; norm_num
  | succ k hk ih =>
    have he : productTo k ≤ 7/18 := (product_decreases (Nat.zero_le _)).trans product_initial.le
    have h : (0:ℝ)<k := by positivity
    have hh : 4/((k:ℝ)+1)^2 + 4/((k:ℝ)+1) ≤ 4/(k:ℝ) := by
      field_simp
      nlinarith
    rw [product_step]
    push_cast
    split
    · nlinarith [mul_le_mul_of_nonneg_right he
        (by positivity : 0≤4/((k:ℝ)+1)^2)]
    linarith [show (0:ℝ)≤4/((k:ℝ)+1)^2 by positivity]

theorem density_lower : (7/450:ℝ) ≤ density := by
  apply le_ciInf
  intro z
  have hh := product_lower (max z 5) (le_max_right _ _)
  have he := product_decreases (le_max_left z 5)
  linarith [show (0:ℝ)≤4/((max z 5:ℕ):ℝ) by positivity]

theorem product_limit : Tendsto productTo atTop (𝓝 density) :=
  tendsto_atTop_ciInf product_decreases ⟨0,fun _ ⟨z,hz⟩ => hz ▸ product_nonneg z⟩

theorem sift_limit (z : ℕ) :
    Tendsto (fun X : ℕ => (#{n ∈ Icc 1 X | passes z n}:ℝ)/X) atTop (𝓝 (productTo z)) := by
  simp_rw [←sift_count]
  rw [←density_product]
  exact periodic_limit (period_positive (through_large z)) (sift_period _)

theorem sample_error (X z : ℕ) (hx : 0<X) (hz : 3≤z) :
    let b := (#{n ∈ Icc 1 X | passes z n}:ℝ)/X
    b - 12/z ≤ (sector X:ℝ)/X ∧ (sector X:ℝ)/X ≤ b := by
  obtain ⟨hl,hu⟩ := finite_truncation X hz
  have hh : (8*X+4)/z*z ≤ 12*X := (Nat.div_mul_le_self _ _).trans (by omega)
  constructor
  · have he : (↑((8*X+4)/z):ℝ)/X ≤ 12/z :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by exact_mod_cast hh)
    have h : (#{n ∈ Icc 1 X | passes z n}:ℝ)/X ≤ (sector X:ℝ)/X + ↑((8*X+4)/z)/X := by
      rw [← add_div]
      unfold sector
      exact div_le_div_of_nonneg_right (by exact_mod_cast hu) (by positivity)
    linarith
  exact div_le_div_of_nonneg_right (by unfold sector;exact_mod_cast hl) (by positivity)

/-- The natural density in Proposition 5.1, with a uniform lower bound
for the associated limiting product over all primes. -/
theorem natural_density : Tendsto (fun X : ℕ => (sector X:ℝ)/X) atTop (𝓝 density) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have ht := product_limit.sub (tendsto_natCast_atTop_atTop.const_div_atTop (12:ℝ))
    rw [sub_zero] at ht
    obtain ⟨z,hz,he⟩ := ((eventually_ge_atTop (3:ℕ)).and (ht.eventually_const_lt ha)).exists
    have hs := (sift_limit z).sub (tendsto_const_nhds (x:=(12:ℝ)/z))
    filter_upwards [hs.eventually_const_lt he,eventually_gt_atTop 0] with X hb hx
    exact hb.trans_le (sample_error X z hx hz).1
  intro a ha
  obtain ⟨z,hz,he⟩ := ((eventually_ge_atTop (3:ℕ)).and
    (product_limit.eventually_lt_const ha)).exists
  filter_upwards [(sift_limit z).eventually_lt_const he,eventually_gt_atTop 0] with X hb hx
  exact lt_of_le_of_lt (sample_error X z hx hz).2 hb

end
end SmallRoots
end
