module

public import SmallRoots.Kernel
public import Mathlib.Data.Nat.ModEq

/-! # Exact rational-square slope criterion, including the denominator -/
namespace SmallRoots
@[expose] public section

/-- Slopes representing the rational square class other than the original slope. -/
def slopes (n : ℕ) : Set ℕ :=
  {k | 1≤k ∧ k≠3 ∧ IsSquare (((k*n+1:ℕ):ℚ)/(3*n+1:ℕ))}

/-- Minimum positive slope in the specified class, excluding three. -/
noncomputable def K (n : ℕ) := sInf (slopes n)

/-- Nontrivial positive representatives, with the representative one removed. -/
def roots (n : ℕ) : Set ℕ := {u | 2≤u ∧ u^2 ≡ 1 [MOD n]}

/-- The first permitted representative. -/
noncomputable def firstRoot (n : ℕ) := sInf (roots n)

/-- The shifted minimum over nonnegative integers. -/
noncomputable def shifted (n : ℕ) := sInf {r : ℕ | n ∣ (r+1)*(r+3)}

end
public section
variable {n a b u k : ℕ}

theorem rational_square (ha : 0<a) (hb : 0<b) :
    IsSquare ((a:ℚ)/b) ↔ sf a=sf b := by
  rw [←square_pair ha hb,← Rat.isSquare_natCast_iff,Nat.cast_mul]
  have h : (b:ℚ)≠0 := by positivity
  constructor
  · intro hs
    convert hs.mul (IsSquare.sq (b:ℚ)) using 1
    field_simp
  intro hs
  convert hs.div (IsSquare.sq (b:ℚ)) using 1
  field_simp

theorem affine_mod (k n : ℕ) : k*n+1 ≡ 1 [MOD n] := by
  rw [add_comm]
  exact Nat.add_mul_mod_self_right 1 k n

theorem slope_iff (hn : 0<n) :
    k ∈ slopes n ↔ 1≤k ∧ ∃ u : ℕ, 0<u ∧ u≠part (3*n+1) ∧ k*n+1=u^2*sf (3*n+1) := by
  unfold slopes
  simp only [Set.mem_ofPred,rational_square (by positivity : 0<k*n+1) (by positivity : 0<3*n+1)]
  constructor
  · rintro ⟨hk,he,hs⟩
    have hu := split (k*n+1)
    rw [hs] at hu
    refine ⟨hk,part (k*n+1),part_pos (by positivity),?_,hu.symm⟩
    intro ht
    rw [ht,split] at hu
    exact he (Nat.mul_right_cancel hn (Nat.add_right_cancel hu.symm))
  rintro ⟨hk,u,hu,he,hh⟩
  refine ⟨hk,?_,unique (by positivity) (free _) hh.symm⟩
  rintro rfl
  exact he (Nat.pow_left_injective (by decide : 2≠0) (Nat.mul_right_cancel (positive _)
    (hh.symm.trans (split _).symm)))

theorem denominator_constraint (hn : 0<n) (hk : k ∈ slopes n) :
    let t := part (3*n+1)
    let s := sf (3*n+1)
    n.Coprime t ∧ ∃ u : ℕ, 0<u ∧ u≠t ∧ k*n+1=u^2*s ∧
      u^2 ≡ t^2 [MOD n] ∧ (n:ℤ) ∣ ((u:ℤ)-t)*(u+t) := by
  have hc : n.Coprime (3*n+1) := by
    rw [Nat.coprime_mul_right_add_right]
    simp
  obtain ⟨_,u,hu,he,hh⟩ := (slope_iff hn).mp hk
  refine ⟨hc.of_dvd_right (part_dvd _),u,hu,he,hh,?_⟩
  have ha := (affine_mod k n).trans (affine_mod 3 n).symm
  have hb : u^2 ≡ part (3*n+1)^2 [MOD n] := by
    apply Nat.ModEq.cancel_left_of_coprime (hc.of_dvd_right (sf_dvd _))
    rw [mul_comm,← hh,mul_comm (sf _),split]
    exact ha
  refine ⟨hb,?_⟩
  have ht := Nat.modEq_iff_dvd.mp hb.symm
  push_cast at ht
  convert ht using 1
  ring

theorem universal (n : ℕ) : (3*n^2+7*n+5)*n+1 = (3*n+1)*(n+1)^2 := by ring

theorem root_minimum (hn : 0<n) : firstRoot n ∈ roots n ∧ firstRoot n≤n+1 := by
  have hh : n+1∈roots n := by
    refine ⟨by omega,?_⟩
    simpa using (affine_mod 1 n).pow 2
  exact ⟨Nat.sInf_mem ⟨_,hh⟩,Nat.sInf_le hh⟩

theorem integer_witness (hn : 0<n) (h : u ∈ roots n) :
    ∃ k ∈ slopes n, k=3*u^2+(u^2-1)/n ∧ 3<k ∧ k≤4*u^2 := by
  obtain ⟨hu,he⟩ := h
  have hu' : 4≤u^2 := by nlinarith
  have hd := (Nat.modEq_iff_dvd' (by omega : 1≤u^2)).mp he.symm
  let k := 3*u^2+(u^2-1)/n
  have hq : k*n+1=u^2*(3*n+1) := by
    rw [show k=3*u^2+(u^2-1)/n from rfl,add_mul,Nat.div_mul_cancel hd]
    nlinarith [Nat.sub_add_cancel (by omega : 1≤u^2)]
  have hs : 3<k := by unfold k; have := Nat.zero_le ((u^2-1)/n);omega
  refine ⟨k,⟨by omega,by omega,?_⟩,rfl,hs,?_⟩
  · rw [rational_square (by positivity) (by positivity),hq,mul_square (by omega) (by positivity)]
  unfold k
  have := Nat.div_le_self (u^2-1) n
  omega

theorem slope_minimum (hn : 0<n) :
    K n ∈ slopes n ∧ K n ≤ 3*(firstRoot n)^2+((firstRoot n)^2-1)/n ∧
    K n ≤ 4*(firstRoot n)^2 := by
  obtain ⟨k,hk,h,_,he⟩ := integer_witness hn (root_minimum hn).1
  exact ⟨Nat.sInf_mem ⟨_,hk⟩,(Nat.sInf_le hk).trans h.le,(Nat.sInf_le hk).trans he⟩

theorem shifted_criterion (n r : ℕ) : n∣(r+1)*(r+3) ↔ r+2 ∈ roots n := by
  simp only [roots,Set.mem_ofPred,and_iff_right (by omega : 2≤r+2)]
  rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' (by positivity : 0<(r+2)^2),
      show (r+2)^2-1=(r+1)*(r+3) by rw [Nat.sub_eq_iff_eq_add (by positivity : 0<(r+2)^2)];ring]

theorem shifted_minimum (hn : 0<n) : shifted n+2=firstRoot n := by
  have hr := (root_minimum hn).1
  have he : firstRoot n-2+2=firstRoot n := Nat.sub_add_cancel hr.1
  have hh : firstRoot n-2 ∈ {r : ℕ | n∣(r+1)*(r+3)} :=
    (shifted_criterion _ _).mpr (by rw [he];exact hr)
  have ht : shifted n+2 ∈ roots n := (shifted_criterion _ _).mp (Nat.sInf_mem ⟨_,hh⟩)
  exact le_antisymm ((Nat.add_le_add_right (Nat.sInf_le hh) 2).trans he.le) (Nat.sInf_le ht)

end
end SmallRoots
