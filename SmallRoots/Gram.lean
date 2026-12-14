module

public import Mathlib.RingTheory.ZMod.LocalRing
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Rat.Cast.Order

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! # The frequency matrix of the split congruence -/
open Finset
open scoped Classical
noncomputable section
namespace SmallRoots
@[expose] public section

/-- All roots, including the identity. -/
def residues (d : ℕ) [NeZero d] :=
  (univ : Finset (ZMod d)).filter fun r => r^2=1

/-- The pairs surviving additive character orthogonality at frequencies h and l. -/
def matching (d : ℕ) [NeZero d] (h l : ℤ) :=
  ((residues d) ×ˢ (residues d)).filter fun rs =>
    (h:ZMod d)*(rs.1-1) = (l:ZMod d)*(rs.2-1)

/-- Rational probability of a matching pair at modulus d. -/
def gram (d : ℕ) [NeZero d] (h l : ℤ) : ℚ :=
  (#(matching d h l):ℚ)/(#(residues d):ℚ)^2

end
public section
variable {d m : ℕ} [NeZero d] [NeZero m]

theorem residues_crt (hc : d.Coprime m) :
    #(residues (d*m)) = #(residues d) * #(residues m) := by
  rw [← card_product]
  let e := ZMod.chineseRemainder hc
  apply card_equiv e.toEquiv
  intro r
  simp only [residues,mem_filter,mem_univ,true_and,mem_product,RingEquiv.toEquiv_eq_coe,
    RingEquiv.coe_toEquiv]
  rw [← e.injective.eq_iff,map_pow,map_one,Prod.ext_iff]
  rfl

theorem matching_crt (hc : d.Coprime m) (h l : ℤ) :
    #(matching (d*m) h l) = #(matching d h l) * #(matching m h l) := by
  rw [← card_product]
  let e := ZMod.chineseRemainder hc
  let f := (e.toEquiv.prodCongr e.toEquiv).trans (Equiv.prodProdProdComm ..)
  apply card_equiv f
  rintro ⟨r,s⟩
  simp only [matching,residues,mem_filter,mem_product,mem_univ,true_and]
  rw [← e.injective.eq_iff (a:=r^2),← e.injective.eq_iff (a:=s^2),
    ← e.injective.eq_iff (a:=(h:ZMod (d*m))*(r-1))]
  simp only [map_one,map_mul,map_sub,map_intCast,Prod.ext_iff,
    pow_two,Prod.fst_one,Prod.snd_one,Prod.fst_mul,Prod.snd_mul,
    Prod.fst_sub,Prod.snd_sub,Prod.fst_intCast,Prod.snd_intCast]
  dsimp [f]
  tauto

theorem gram_crt (hc : d.Coprime m) (h l : ℤ) :
    gram (d*m) h l = gram d h l * gram m h l := by
  unfold gram
  rw [matching_crt hc,residues_crt hc]
  push_cast
  ring

theorem gram_le (h l : ℤ) : gram d h l ≤ 1 := by
  have hp : 0<#(residues d) := card_pos.mpr ⟨1,by simp [residues]⟩
  unfold gram
  rw [div_le_iff₀ (by positivity),one_mul]
  have hh : #(matching d h l) ≤ #(residues d)^2 :=
    (card_le_card (filter_subset _ _)).trans (by rw [card_product,pow_two])
  exact_mod_cast hh

section
variable [IsLocalRing (ZMod d)] {h l : ℤ}

theorem split_roots (ht : IsUnit (2:ZMod d)) :
    residues d = {1,-1} := by
  ext r
  simp only [residues,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
  constructor
  · intro he
    have hh : IsUnit ((1-r)+(r+1)) := by convert ht using 1;ring
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hh with hu|hu
    · right
      apply hu.mul_left_cancel
      linear_combination -he
    left
    apply hu.mul_left_cancel
    linear_combination he
  rintro (rfl|rfl) <;> ring

omit [NeZero d] in
theorem signs_ne (ht : IsUnit (2:ZMod d)) : (1:ZMod d)≠ -1 := by
  intro he
  apply ht.ne_zero
  linear_combination he

theorem gram_diagonal (ht : IsUnit (2:ZMod d)) (hh : (h:ZMod d)≠0) :
    gram d h h=1/2 := by
  have hn : (h:ZMod d)*(-1-1)≠0 := by
    intro he
    apply hh
    apply ht.mul_left_cancel
    linear_combination -he
  have he : matching d h h={(1,1),(-1,-1)} := by
    unfold matching
    rw [split_roots ht]
    ext ⟨x,y⟩
    simp only [mem_filter,mem_product,mem_insert,mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl|rfl,rfl|rfl⟩,he⟩ <;> simp_all [Ne.symm hn]
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp
  unfold gram
  rw [he,split_roots ht]
  norm_num [card_insert_of_notMem,signs_ne ht]

theorem gram_off (ht : IsUnit (2:ZMod d)) (hh : (h:ZMod d)≠0)
    (hl : (l:ZMod d)≠0) (hd : (h:ZMod d)≠l) : gram d h l=1/4 := by
  have h0 (a : ZMod d) (ha : a≠0) : a*(-1-1)≠0 := by
    intro he
    apply ha
    apply ht.mul_left_cancel
    linear_combination -he
  have h1 : (h:ZMod d)*(-1-1)≠(l:ZMod d)*(-1-1) := by
    intro he
    apply hd
    apply ht.mul_left_cancel
    linear_combination -he
  have he : matching d h l={(1,1)} := by
    unfold matching
    rw [split_roots ht]
    ext ⟨x,y⟩
    simp only [mem_filter,mem_product,mem_insert,mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl|rfl,rfl|rfl⟩,he⟩ <;>
        simp_all [h0 _ hh,Ne.symm (h0 _ hl)]
    rintro ⟨rfl,rfl⟩
    simp
  unfold gram
  rw [he,split_roots ht]
  norm_num [card_insert_of_notMem,signs_ne ht]

end

end
end SmallRoots
end
