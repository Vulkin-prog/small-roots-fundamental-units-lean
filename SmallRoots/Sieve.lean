module

public import SmallRoots.Sector

/-! # Exact local description of the squarefree sector -/
open Finset
open scoped Classical
namespace SmallRoots
@[expose] public section

/-- Sifted conditions for the minimal square part. -/
def passes (z n : ℕ) :=
  ¬16∣D n ∧ ¬9∣D n ∧ ∀ p : ℕ, p.Prime → 5≤p → p≤z → ¬p^2∣D n

end
public section
variable {n z : ℕ}

theorem sector_iff (hn : 0<n) : part (D n)=2 ↔ Squarefree (q n*B n) := by
  constructor
  · intro h
    rw [←sector_factor h]
    exact free _
  intro hs
  have he : sf (D n) = q n*B n := unique (D_pos hn) hs (a:=2) (factor n).symm
  have hh := split (D n)
  rw [he] at hh
  have hp : 0<q n*B n := by have := tri_pos hn;unfold B;positivity
  exact Nat.pow_left_injective (by decide : 2≠0)
    (Nat.mul_right_cancel hp (hh.trans (factor n)))

theorem odd_forbidden {p : ℕ} (hp : p.Prime) (h : p≠2) :
    p^2∣D n ↔ p^2∣q n*B n := by
  have hc : (p^2).Coprime 4 :=
    ((Nat.coprime_primes hp Nat.prime_two).mpr h).pow 2 2
  rw [factor]
  exact ⟨hc.dvd_of_dvd_mul_left,fun hd => dvd_mul_of_dvd_right hd _⟩

theorem two_forbidden (n : ℕ) : 16∣D n ↔ 2*2∣q n*B n := by
  rw [factor,show 16=4*(2*2) by decide]
  exact Nat.mul_dvd_mul_iff_left (by decide : 0<4)

theorem local_all (hn : 0<n) : part (D n)=2 ↔ ∀ z, passes z n := by
  rw [sector_iff hn,Nat.squarefree_iff_prime_squarefree]
  constructor
  · intro h z
    refine ⟨fun hd => h 2 Nat.prime_two ((two_forbidden n).mp hd),
      fun hd => h 3 Nat.prime_three ((odd_forbidden Nat.prime_three (by decide)).mp hd),?_⟩
    intro p hp hl _ hd
    exact h p hp (by rw [←sq];exact (odd_forbidden hp (by omega)).mp hd)
  intro h p hp hd
  rw [←sq] at hd
  rcases eq_or_ne p 2 with rfl|he
  · exact (h 2).1 ((two_forbidden n).mpr hd)
  have hh := (odd_forbidden hp he).mpr hd
  rcases eq_or_ne p 3 with rfl|h'
  · exact (h 3).2.1 hh
  have h4 : p≠4 := by rintro rfl;exact absurd hp (by decide)
  exact (h p).2.2 p hp (by have := hp.two_le;omega) le_rfl hh

theorem finite_truncation (X : ℕ) (hz : 3≤z) :
    let exactSet := (Icc 1 X).filter (fun n => part (D n)=2)
    let upper := (Icc 1 X).filter (passes z)
    #exactSet≤#upper ∧ #upper≤#exactSet+(8*X+4)/z := by
  constructor
  · apply card_le_card
    intro n hn
    obtain ⟨hn,h⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hn,(local_all (mem_Icc.mp hn).1).mp h _⟩
  refine (card_le_card ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_left (sector_tail X hz) _))
  intro n hn
  obtain ⟨hn,h⟩ := mem_filter.mp hn
  by_cases h' : part (D n)=2
  · exact mem_union_left _ (mem_filter.mpr ⟨hn,h'⟩)
  apply mem_union_right
  refine mem_filter.mpr ⟨hn,?_⟩
  by_contra hb
  apply h'
  apply (local_all (mem_Icc.mp hn).1).mpr
  intro t
  refine ⟨h.1,h.2.1,?_⟩
  intro p hp hl _ hd
  rcases le_or_gt p z with he|he
  · exact h.2.2 p hp hl he hd
  exact hb ⟨p,hp,he,hd⟩

end
end SmallRoots
