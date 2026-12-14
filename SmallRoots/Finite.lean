module

public import SmallRoots.Check
import Mathlib.Tactic.IntervalCases

/-! # Exact exceptional set through twenty thousand -/
open Finset
open scoped Classical
namespace SmallRoots
public section
variable {p n x : ℕ}

theorem prime_list (hp : p.Prime) (ho : Odd p) (h : p ≤ Nat.log 2 (38*20000^2)) :
    p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 := by
  rw [show Nat.log 2 (38*20000^2)=33 by decide +kernel] at h
  interval_cases p <;> first | decide | exact absurd hp (by decide) | exact absurd ho (by decide)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem finite_search (hp : p.Prime) (ho : Odd p) (h : p ≤ Nat.log 2 (38*20000^2))
    (hx : 3≤x) (hh : (x-1)^p<38*20000^2) : good p x=true := by
  rcases prime_list hp ho h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hb : x<2479 := by
      by_contra! h
      exact (not_le.mpr hh) ((show 38*20000^2 ≤ 2478^3 by decide).trans
        (Nat.pow_le_pow_left (by omega) _))
    by_cases h : x<259
    · exact scan_sound (by decide +kernel : scan 3 3 256=true) (by omega) (by omega)
    by_cases h : x<515
    · exact scan_sound (by decide +kernel : scan 3 259 256=true) (by omega) (by omega)
    by_cases h : x<771
    · exact scan_sound (by decide +kernel : scan 3 515 256=true) (by omega) (by omega)
    by_cases h : x<1027
    · exact scan_sound (by decide +kernel : scan 3 771 256=true) (by omega) (by omega)
    by_cases h : x<1283
    · exact scan_sound (by decide +kernel : scan 3 1027 256=true) (by omega) (by omega)
    by_cases h : x<1539
    · exact scan_sound (by decide +kernel : scan 3 1283 256=true) (by omega) (by omega)
    by_cases h : x<1795
    · exact scan_sound (by decide +kernel : scan 3 1539 256=true) (by omega) (by omega)
    by_cases h : x<2051
    · exact scan_sound (by decide +kernel : scan 3 1795 256=true) (by omega) (by omega)
    by_cases h : x<2307
    · exact scan_sound (by decide +kernel : scan 3 2051 256=true) (by omega) (by omega)
    exact scan_sound (by decide +kernel : scan 3 2307 172=true) (by omega) (by omega)
  · have hb : x<110 := by
      by_contra! h
      exact (not_le.mpr hh) ((show 38*20000^2 ≤ 109^5 by decide).trans
        (Nat.pow_le_pow_left (by omega) _))
    exact scan_sound (by decide +kernel : scan 5 3 107=true) (by omega) (by omega)
  · have hb : x<30 := by
      by_contra! h
      exact (not_le.mpr hh) ((show 38*20000^2 ≤ 29^7 by decide).trans
        (Nat.pow_le_pow_left (by omega) _))
    exact scan_sound (by decide +kernel : scan 7 3 27=true) (by omega) (by omega)
  · have hb : x<10 := by
      by_contra! h
      exact (not_le.mpr hh) ((show 38*20000^2 ≤ 9^11 by decide).trans
        (Nat.pow_le_pow_left (by omega) _))
    exact scan_sound (by decide +kernel : scan 11 3 7=true) (by omega) (by omega)
  · have hb : x<8 := by
      by_contra! h
      exact (not_le.mpr hh) ((show 38*20000^2 ≤ 7^13 by decide).trans
        (Nat.pow_le_pow_left (by omega) _))
    exact scan_sound (by decide +kernel : scan 13 3 5=true) (by omega) (by omega)
  · have hb : x<5 := by
      by_contra! h
      exact (not_le.mpr hh) ((show 38*20000^2 ≤ 4^17 by decide).trans
        (Nat.pow_le_pow_left (by omega) _))
    exact scan_sound (by decide +kernel : scan 17 3 2=true) (by omega) (by omega)
  · have hb : x<5 := by
      by_contra! h
      exact (not_le.mpr hh) ((show 38*20000^2 ≤ 4^19 by decide).trans
        (Nat.pow_le_pow_left (by omega) _))
    exact scan_sound (by decide +kernel : scan 19 3 2=true) (by omega) (by omega)
  · have hb : x<4 := by
      by_contra! h
      exact (not_le.mpr hh) ((show 38*20000^2 ≤ 3^23 by decide).trans
        (Nat.pow_le_pow_left (by omega) _))
    exact scan_sound (by decide +kernel : scan 23 3 1=true) (by omega) (by omega)
  · have hb : x<4 := by
      by_contra! h
      exact (not_le.mpr hh) ((show 38*20000^2 ≤ 3^29 by decide).trans
        (Nat.pow_le_pow_left (by omega) _))
    exact scan_sound (by decide +kernel : scan 29 3 1=true) (by omega) (by omega)
  · have hb : x<4 := by
      by_contra! h
      exact (not_le.mpr hh) ((show 38*20000^2 ≤ 3^31 by decide).trans
        (Nat.pow_le_pow_left (by omega) _))
    exact scan_sound (by decide +kernel : scan 31 3 1=true) (by omega) (by omega)

theorem small_odd (hp : p.Prime) (ho : Odd p) (h : n ∈ powers p 20000) :
    n=2 ∨ n=8 := by
  obtain ⟨x,hx,hc,hh,hp'⟩ := odd_trace ho h
  exact good_sound (finite_search hp ho hp' hx hh) hc

/-- All ten indices in the paper's check, independently of any
completeness claim about integral points on the cubic. -/
theorem twenty_thousand :
    exceptions 20000 = {1,2,8,16,49,288,560,1681,9800,19040} := by
  ext n
  constructor
  · intro hn
    obtain ⟨h,h'⟩ := mem_Icc.mp (mem_filter.mp hn).1
    rcases all_powers hn with hh|⟨p,hp,ho,he,_⟩
    · have hq := (square_table n h h').mp hh
      simp only [mem_insert,mem_singleton] at hq ⊢
      omega
    have := small_odd hp ho he
    simp only [mem_insert,mem_singleton]
    omega
  intro hn
  simp only [mem_insert,mem_singleton] at hn
  by_cases h : n=2
  · subst n
    obtain ⟨u,hu,he⟩ := cube_witness (Or.inl rfl : 2=2 ∨ 2=8)
    have hp : 1<u := by
      by_contra! hb
      have hh := (show Odd 3 by decide).strictMono_pow.monotone hb
      simp only [he,one_pow] at hh
      linarith [U_large (by decide : 0<2)]
    exact mem_filter.mpr ⟨by decide,(nonfundamental (by decide : 0<2)).mpr
      ⟨u,hu,hp,3,by decide,he⟩⟩
  apply squares_exceptional
  apply (square_table n (by omega) (by omega)).mpr
  simp only [mem_insert,mem_singleton]
  omega

end
end SmallRoots
