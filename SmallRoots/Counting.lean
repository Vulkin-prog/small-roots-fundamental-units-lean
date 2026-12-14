module

/- Adapted from split-quartic-moments-lean, QuarticMoments/Counting.lean, by Brice Pouly.
   Apache-2.0, commit 9c94bd7d785602a849cf9ab56f88b62dda1c8982. See docs/reuse.json. -/

public import SmallRoots.Kernel
import Mathlib.Tactic.GCongr

/-! # Finite counting by images, fibres and positive dyadic sizes -/

open Finset
namespace SmallRoots
public section
variable {α β : Type} {S : Finset α} {T : Finset β} {A B : ℕ}

theorem count_image (f : α → β) (hm : ∀ a ∈ S, f a ∈ T)
    (hi : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a=b) (ht : #T ≤ B) : #S ≤ B :=
  (card_le_card_of_injOn f (fun a ha => hm a ha) (fun a ha b hb => hi a ha b hb)).trans ht

theorem count_fibres [DecidableEq β] (f : α → β)
    (hm : ∀ a ∈ S, f a ∈ T) (ht : #T ≤ A)
    (hf : ∀ b ∈ T, ∀ s : Finset α, (∀ a ∈ s, a ∈ S ∧ f a = b) → #s ≤ B) :
    #S ≤ A*B := by
  rw [card_eq_sum_card_fiberwise (s:=S) (t:=T) (f:=f) (fun a ha => hm a ha)]
  calc
    _ ≤ ∑ _b ∈ T, B := sum_le_sum fun b hb => hf b hb _ fun _ h => mem_filter.mp h
    _ ≤ _ := by simpa using Nat.mul_le_mul_right B ht

theorem count_cover [DecidableEq α] (c : β → Finset α)
    (hm : ∀ a ∈ S, ∃ b ∈ T, a ∈ c b) (ht : #T ≤ A)
    (hf : ∀ b ∈ T, #(c b) ≤ B) : #S ≤ A*B := by
  calc
    _ ≤ #(T.biUnion c) := card_le_card fun a ha => mem_biUnion.mpr (hm a ha)
    _ ≤ ∑ b ∈ T, #(c b) := card_biUnion_le
    _ ≤ ∑ _b ∈ T, B := sum_le_sum hf
    _ ≤ _ := by simpa using Nat.mul_le_mul_right B ht

theorem count_cases (p : α → Prop)
    (h₁ : ∀ s : Finset α, (∀ a ∈ s, a ∈ S ∧ p a) → #s ≤ A)
    (h₂ : ∀ s : Finset α, (∀ a ∈ s, a ∈ S ∧ ¬ p a) → #s ≤ B) :
    #S ≤ A+B := by
  classical
  conv_lhs => rw [← card_filter_add_card_filter_not p]
  exact Nat.add_le_add (h₁ _ fun _ h => mem_filter.mp h) (h₂ _ fun _ h => mem_filter.mp h)

/-- Bound a family by its largest value within the selected set. -/
theorem count_nonempty (h : S.Nonempty → #S ≤ A) : #S ≤ A := by
  rcases S.eq_empty_or_nonempty with h₀ | h₀
  · simp [h₀]
  exact h h₀

/-- All fibres with comparable positive sizes are charged to the member
with largest key. The splitting is by fibre size alone. -/
theorem by_size [DecidableEq β] (f : α → β) (t : β → ℕ) {L : ℕ}
    (hL : Nat.log 2 #S + 1 ≤ L)
    (h : ∀ b ∈ S.image f, #{a ∈ S.image f | t a ≤ t b} * #{x ∈ S | f x = b} ≤ B) :
    #S ≤ L * (2 * B) := by
  classical
  let T := S.image f
  let fibres := fun b => #{a ∈ S | f a = b}
  have hp (b) (hb : b ∈ T) : 0 < fibres b := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  let dy := fun b => Nat.log 2 (fibres b)
  rw [card_eq_sum_card_fiberwise (s:=S) (t:=T) (f:=f) (fun a ha => mem_image_of_mem f ha)]
  change ∑ b ∈ T, fibres b ≤ _
  let J := range L
  have hm (b) (hb : b ∈ T) : dy b ∈ J :=
    mem_range.mpr (lt_of_le_of_lt (Nat.log_mono_right (card_filter_le _ _)) hL)
  rw [← sum_fiberwise_of_maps_to hm fibres]
  suffices hi : ∀ i ∈ J, ∑ b ∈ T with dy b = i, fibres b ≤ 2*B by
    simpa [J] using sum_le_sum hi
  intro i _
  let U := T.filter fun b => dy b = i
  change ∑ b ∈ U, fibres b ≤ _
  rcases U.eq_empty_or_nonempty with hu | hu
  · simp [hu]
  obtain ⟨b,hb,hmax⟩ := U.exists_max_image t hu
  obtain ⟨hbT,hbi⟩ := mem_filter.mp hb
  have hcard : #U ≤ #{a ∈ T | t a ≤ t b} :=
    card_le_card fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,hmax a ha⟩
  have hcost (c) (hc : c ∈ U) : fibres c ≤ 2 * (fibres b) := by
    have hc' : dy c = dy b := (mem_filter.mp hc).2.trans hbi.symm
    calc
      _ ≤ 2^(dy c + 1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (fibres c)).le
      _ ≤ _ := by
        rw [hc',pow_succ']
        exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (hp b hbT).ne')
  calc
    _ ≤ ∑ _c ∈ U, 2 * fibres b := sum_le_sum hcost
    _ = 2 * (#U * fibres b) := by simp [mul_left_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hcard).trans (h b hbT))

end
end SmallRoots
