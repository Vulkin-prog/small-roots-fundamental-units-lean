module

public import SmallRoots.Density
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! # A one-sided Abel inequality and logarithmic density -/
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace SmallRoots
@[expose] public section

/-- Ordinary partial sum starting at one. -/
def total (f : ℕ → ℝ) (N : ℕ) := ∑ n ∈ Icc 1 N, f n

/-- Logarithmically weighted partial sum starting at one. -/
def logSum (f : ℕ → ℝ) (N : ℕ) := ∑ n ∈ Icc 1 N, f n/(n:ℝ)

end
public section
variable {f : ℕ → ℝ} {a b C : ℝ}

theorem abel_bound (h : ∀ n : ℕ, 0≤total f n-a*n+C) (N : ℕ) :
    a*(harmonic N:ℝ)+(total f N-a*N+C)/(N+1:ℝ) ≤ logSum f N+C := by
  induction N with
  | zero => simp [total,logSum]
  | succ N ih =>
    have he := div_le_div_of_nonneg_left (h (N+1)) (by positivity : 0<(N:ℝ)+1)
      (by linarith : (N:ℝ)+1≤(N:ℝ)+1+1)
    have ht : total f (N+1)=total f N+f (N+1) := sum_Icc_succ_top (by omega) _
    have hl : logSum f (N+1)=logSum f N+f (N+1)/(↑(N+1:ℕ):ℝ) :=
      sum_Icc_succ_top (by omega) _
    rw [hl,harmonic_succ];push_cast at he ⊢
    apply le_trans (add_le_add le_rfl he)
    rw [ht]
    convert add_le_add_left ih (f (N+1)/((N:ℝ)+1)) using 1 <;> field_simp <;> ring

theorem harmonic_limit :
    Tendsto (fun n : ℕ => (harmonic n:ℝ)/Real.log n) atTop (𝓝 1) := by
  have hh := (Real.tendsto_harmonic_sub_log.div_atTop
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).add
    (tendsto_const_nhds (x:=(1:ℝ)))
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hp := Real.log_pos (show (1:ℝ)<n by exact_mod_cast hn)
  simp only [Function.comp_apply]
  field_simp
  ring

theorem abel_lower (h : Tendsto (fun n : ℕ => total f n/n) atTop (𝓝 b)) (ha : a<b) :
    ∀ᶠ n : ℕ in atTop, a < logSum f n/Real.log n := by
  obtain ⟨r,hr,hr'⟩ := exists_between ha
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((h.eventually_const_lt hr').and (eventually_gt_atTop 0))
  let C := ∑ i ∈ range N, |total f i-r*i|
  have hc : ∀ n : ℕ, 0≤total f n-r*n+C := by
    intro n
    rcases lt_or_ge n N with hn|hn
    · have hq : |total f n-r*n| ≤ C :=
        single_le_sum (f:=fun i => |total f i-r*i|) (fun _ _ => abs_nonneg _) (mem_range.mpr hn)
      linarith [(abs_le.mp hq).1]
    have hh := (lt_div_iff₀ (show (0:ℝ)<n by exact_mod_cast (hN n hn).2)).mp (hN n hn).1
    have := show 0≤C from sum_nonneg fun i _ => abs_nonneg _
    linarith
  have ht := (harmonic_limit.const_mul r).sub
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop C)
  rw [mul_one,sub_zero] at ht
  filter_upwards [ht.eventually_const_lt hr,eventually_gt_atTop 1] with n he hn
  apply lt_of_lt_of_le he
  simp only [Function.comp_apply,←mul_div_assoc,←sub_div]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by exact_mod_cast hn)).le
  linarith [abel_bound hc n,div_nonneg (hc n) (by positivity : 0≤(n:ℝ)+1)]

theorem log_of_ordinary (h : Tendsto (fun n : ℕ => total f n/n) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => logSum f n/Real.log n) atTop (𝓝 b) := by
  apply tendsto_order.mpr
  refine ⟨fun _ ha => abel_lower h ha,?_⟩
  intro a ha
  have he : Tendsto (fun n : ℕ => total (fun i => -f i) n/n) atTop (𝓝 (-b)) := by
    simpa [total,neg_div] using h.neg
  simpa [logSum,neg_div] using abel_lower he (neg_lt_neg ha)

/-- The same positive density with logarithmic weighting. -/
theorem logarithmic_density :
    Tendsto (fun n : ℕ => logSum (fun i => if part (D i)=2 then 1 else 0) n/Real.log n)
      atTop (𝓝 density) := by
  apply log_of_ordinary
  simpa only [total,sum_boole,sector] using natural_density

end
end SmallRoots
end
