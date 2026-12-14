module

public import SmallRoots.SquareCount

/-! # Recovering the squarefree radicand from a conjugate difference -/
open Finset
open scoped Classical
namespace SmallRoots
public section
variable {d n m : ℕ} {u v : ℝ}

theorem rational_class {a : ℚ} (hd : Squarefree d) (hm : 0<m) (h : (m:ℝ)=a^2*d) :
    sf m=d := by
  have he : (m:ℚ)=a^2*d := by exact_mod_cast h
  have hc := Rat.sq_mul_squarefree_unique (Int.squarefree_natCast.mpr (free m))
    (Int.squarefree_natCast.mpr hd) (part m) a (by exact_mod_cast (part_pos hm).ne')
    (by push_cast;rw [←he];exact_mod_cast split m)
  exact_mod_cast hc

theorem difference_class (hd : Squarefree d) (hc : conjugates d u v)
    (hm : 0<m) (he : (u-v)^2=m) : sf m=d := by
  obtain ⟨a,b,rfl,rfl⟩ := hc
  refine rational_class (a:=2*b) hd hm ?_
  push_cast
  rw [← he]
  linear_combination 4*(b:ℝ)^2*Real.sq_sqrt (Nat.cast_nonneg d)

theorem real_discriminant (ha : unitPair d u v) (hu : 1<u) :
    ∃ m x : ℕ, 0<m ∧ (u-v)^2=m ∧ (x^2=m+4 ∨ x^2+4=m) := by
  obtain ⟨x,hx,ht⟩ := trace_pos ha hu
  rcases ha.2.2.2 with he|he
  · obtain ⟨y,hy,hy'⟩ := positive_norm_trace ha hu he
    have hh : 4<y^2 := by nlinarith
    refine ⟨y^2-4,y,by omega,?_,Or.inl (by omega)⟩
    rw [Nat.cast_sub (by omega)]
    push_cast;nlinarith
  refine ⟨x^2+4,x,by omega,?_,Or.inr rfl⟩
  push_cast;nlinarith

theorem even_field_bound (hd : Squarefree d) (he : Even d)
    (ha : unitPair d u v) (hu : 1<u) : (d:ℝ)<u^2 := by
  obtain ⟨m,x,hm,hq,hx⟩ := real_discriminant ha hu
  have hc := difference_class hd ha.1 hm hq
  have hs := split m
  rw [hc] at hs
  have hem : Even m := hs ▸ Even.mul_left he _
  have hex : Even x := (Nat.even_pow' (by decide : 2≠0)).mp (by
    simp only [Nat.even_iff] at hem ⊢
    omega)
  obtain ⟨y,hy⟩ := hex
  have hf : 4∣m := by
    have he' : x^2=4*y^2 := by rw [hy];ring
    omega
  obtain ⟨k,hk⟩ := hf
  have hp : 0<k := Nat.pos_of_mul_pos_left (hk ▸ hm : 0<4*k)
  have he' : sf k=d := by
    rw [← mul_square (by decide : 0<2) hp]
    exact (show sf (2^2*k)=sf m by rw [hk];rfl).trans hc
  have hj : d≤k := he' ▸ sf_le hp
  have hmk : 4*(d:ℝ)≤m := by exact_mod_cast (show 4*d≤m by omega)
  have hv := conjugate_bounds ha hu
  nlinarith [sq_nonneg (u-v),mul_pos (show 0<2*u-(u-v) by linarith)
    (show 0<2*u+(u-v) by linarith)]

theorem sector_factor (h : part (D n)=2) : sf (D n)=q n*B n := by
  have he := split (D n)
  rw [h] at he
  have hf := factor n
  omega

theorem sector_even (h : part (D n)=2) : Even (sf (D n)) := by
  rw [sector_factor h,Nat.even_mul,B,Nat.even_iff,Nat.even_iff]
  omega

theorem sector_large (hn : 3≤n) (h : part (D n)=2) :
    U n < (sf (D n):ℝ) := by
  have hh : 6≤q n := by nlinarith [tri n]
  apply (U_bounds (by omega : 0<n)).2.trans
  rw [sector_factor h,tri_coord,B]
  exact_mod_cast (show 2*(18*q n+1)<q n*(9*q n+1) by nlinarith)

theorem sector_fundamental (hn : 0<n) (h : part (D n)=2) :
    fundamental (sf (D n)) (U n) ↔ n≠1 := by
  constructor
  · intro hm he
    subst n
    have hh := (square_test (by decide : 0<1)).mpr
      (Or.inl (show IsSquare (q 1) from ⟨1,rfl⟩))
    exact (mem_filter.mp (squares_exceptional 1
      (show 1 ∈ powers 2 1 from mem_filter.mpr ⟨by decide,hh⟩))).2 hm
  intro he
  have ht : n≠2 := by
    rintro rfl
    have hf := free (D 2)
    rw [sector_factor h] at hf
    exact Nat.squarefree_iff_prime_squarefree.mp hf 2 Nat.prime_two (by decide)
  by_contra hb
  obtain ⟨w,⟨v,hv⟩,hw,k,hk,h'⟩ := (nonfundamental hn).mp hb
  have hl := even_field_bound (free _) (sector_even h) hv hw
  have hu := sector_large (by omega) h
  exact (not_le.mpr (hu.trans hl)) (h' ▸ pow_le_pow_right₀ hw.le hk)

end
end SmallRoots
