module

public import SmallRoots.Cubes

/-! # The uniform cutoff, retaining the square in the point-count exponent -/
open Finset
open scoped Classical
namespace SmallRoots
@[expose] public section

/-- Uniform integral-point input in the original coordinates.
Only the positive trace branch is needed. A finite bound at three
is sufficient and may be absorbed into the same constant. -/
def pointBound (C : ℕ) :=
  ∀ p : ℕ, p.Prime → Odd p → ∀ S : Finset (ℕ × ℕ),
    (∀ a ∈ S, 3≤a.1 ∧ (a.2:ℤ)^2=2*dickson a.1 p+5) → #S ≤ 2^(C*p^2)

end
public section
variable {X L C p : ℕ}

theorem point_transfer (hc : pointBound C) (hp : p.Prime) (ho : Odd p) (X : ℕ) :
    #(powers p X) ≤ 2^(C*p^2) := by
  have he (n) (hn : n ∈ powers p X) : ∃ x, 3≤x ∧ curve p n x :=
    ((odd_iff ho).mp hn).2.2
  choose! f hf using he
  let g (n : ℕ) := (f n,6*n+3)
  have hg : Set.InjOn g ↑(powers p X) := by
    intro a _ b _ he
    have := congrArg Prod.snd he
    change 6*a+3=6*b+3 at this
    omega
  rw [← card_image_of_injOn hg]
  apply hc p hp ho
  intro a ha
  obtain ⟨n,hn,rfl⟩ := mem_image.mp ha
  exact hf n hn

theorem height_scale (hx : X≤2^(L^3)) : 38*X^2 ≤ 2^(6+2*L^3) := by
  rw [pow_add,mul_comm 2 (L^3),pow_mul]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hx 2)

theorem large_power (hx : X≤2^(L^3)) (hl : L≤p) (ho : Odd p) :
    #(powers p X) ≤ 2^(6+2*L^2) := by
  have he (n) (hn : n ∈ powers p X) : ∃ x, 3≤x ∧ curve p n x ∧ (x-1)^p<38*X^2 := by
    obtain ⟨x,hh,hc,hb,_⟩ := odd_trace ho hn
    exact ⟨x,hh,hc,hb⟩
  choose! f hf using he
  refine count_image (T:=Icc 1 (2^(6+2*L^2))) f ?_
    (fun a ha b hb he => curve_unique (he ▸ (hf a ha).2.1) (hf b hb).2.1) (by simp)
  intro n hn
  obtain ⟨ht,_,hb⟩ := hf n hn
  refine mem_Icc.mpr ⟨by omega,?_⟩
  by_contra! h
  have hm : 2^(6+2*L^2)≤f n-1 := by omega
  have hp : 1≤p := by obtain ⟨i,rfl⟩ := ho;omega
  have hq : 6+2*L^3 ≤ (6+2*L^2)*p := by nlinarith [Nat.mul_le_mul_left (L^2) hl]
  apply (not_le.mpr hb)
  refine (height_scale hx).trans ((Nat.pow_le_pow_right (by decide : 0<2) hq).trans ?_)
  rw [pow_mul]
  exact Nat.pow_le_pow_left hm _

theorem log_cost (hx : X≤2^(L^3)) : Nat.log 2 (38*X^2) ≤ 6+2*L^3 :=
  (Nat.log_mono_right (height_scale hx)).trans (Nat.log_pow (by decide : 1<2) _).le

theorem coarse_bound (hc : pointBound C) (hx : X≤2^(L^3)) :
    #(exceptions X) ≤ 2*(L^3+1)+(6+2*L^3+1)*2^(C*L^2+(6+2*L^2)) := by
  let S := (range (6+2*L^3+1)).filter (fun p => p.Prime ∧ Odd p)
  have hk : exceptions X ⊆ powers 2 X ∪ S.biUnion (fun p => powers p X) := by
    intro n hn
    rcases all_powers hn with h|⟨p,hp,ho,he,ht⟩
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (ht.trans (log_cost hx))),hp,ho⟩,he⟩)
  apply (card_le_card hk).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · have hh : Nat.log 5 X ≤ L^3 := by
      have := Nat.log_mono_right (b:=5) (hx.trans (Nat.pow_le_pow_left (by decide : 2≤5) _))
      rwa [Nat.log_pow (by decide : 1<5)] at this
    exact (square_upper X).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hh _))
  refine count_cover (T:=S) (fun p => powers p X)
    (fun _ ha => mem_biUnion.mp ha) ((card_filter_le _ _).trans (card_range _).le) ?_
  intro p hp
  obtain ⟨_,hp,ho⟩ := mem_filter.mp hp
  rcases le_total p L with h|h
  · exact (point_transfer hc hp ho X).trans (Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul_left C (Nat.pow_le_pow_left h 2)).trans (Nat.le_add_right _ _)))
  exact (large_power hx h ho).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))

/-- Theorem 1.1 at every integer scale. For a given X use the
least positive L with X at most two raised to L cubed. -/
theorem exception_upper (hc : pointBound C) (hL : 1≤L) (hx : X≤2^(L^3)) :
    #(exceptions X) ≤ 2^((C+15)*L^2) := by
  have hz : L≤L^2 := by nlinarith
  have hh : 2*(L^3+1)+(6+2*L^3+1) ≤ 2^(7*L^2) := by
    calc
      _ ≤ 16*L^3 := by nlinarith [Nat.pow_le_pow_left hL 3]
      _ ≤ 2^4*(2^L)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3)
      _ ≤ _ := by rw [← pow_mul,← pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
  let a := 2^(C*L^2+(6+2*L^2))
  refine (coarse_bound hc hx).trans ?_
  calc
    _ ≤ (2*(L^3+1)+(6+2*L^3+1))*a := by
      rw [add_mul (2*(L^3+1)) (6+2*L^3+1) a]; exact Nat.add_le_add_right
        (Nat.le_mul_of_pos_right _ (by unfold a;positivity : 0<a)) _
    _ ≤ 2^(7*L^2)*a := Nat.mul_le_mul_right _ hh
    _ ≤ _ := by
      unfold a
      rw [←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)

end
end SmallRoots
