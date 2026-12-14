module

public import SmallRoots.Gram
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # Exact second moments over all dilations -/
open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace SmallRoots
@[expose] public section

/-- Average of the standard additive character over the translated roots. -/
def rootSum {d : ℕ} [NeZero d] (a : ZMod d) :=
  (∑ r ∈ residues d, ZMod.stdAddChar (a*(r-1)))/(#(residues d):ℂ)

end
public section
variable {d : ℕ} [NeZero d]

theorem char_pair (x y : ZMod d) :
    ZMod.stdAddChar x * conj (ZMod.stdAddChar y) = ZMod.stdAddChar (x-y) := by
  rw [AddChar.map_sub_eq_div,div_eq_mul_inv,ZMod.stdAddChar_apply y,
    ← Circle.coe_inv_eq_conj,Circle.coe_inv]

theorem root_pair (h l : ℤ) (a : ZMod d) :
    rootSum (a*(h:ZMod d)) * conj (rootSum (a*(l:ZMod d))) =
    (∑ rs ∈ residues d ×ˢ residues d, ZMod.stdAddChar
      (a*((h:ZMod d)*(rs.1-1) - (l:ZMod d)*(rs.2-1)))) / (#(residues d):ℂ)^2 := by
  unfold rootSum
  rw [map_div₀,map_sum,map_natCast,div_mul_div_comm,pow_two,sum_product]
  rw [sum_mul]
  simp only [mul_sum,char_pair,mul_sub a,mul_assoc]

/-- The full Gram matrix, with unrestricted integer frequencies and arbitrary positive modulus. -/
theorem moment_identity (d : ℕ) [NeZero d] (h l : ℤ) :
    (∑ a : ZMod d, rootSum (a*(h:ZMod d)) * conj (rootSum (a*(l:ZMod d)))) / (d:ℂ) = gram d h l := by
  simp_rw [root_pair]
  rw [← sum_div,sum_comm]
  simp_rw [fun b => AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar d),
    ZMod.card,sub_eq_zero]
  have hh : ∀ (P : Prop) [Decidable P], ((if P then d else 0 : ℕ):ℂ) =
      if P then (d:ℂ) else 0 := by intro P _;split <;> simp
  simp_rw [hh]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  unfold gram matching
  push_cast
  have hn : (d:ℂ)≠0 := by exact_mod_cast NeZero.ne d
  field_simp

end
end SmallRoots
end
