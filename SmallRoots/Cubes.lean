module

public import SmallRoots.Converse

/-! # The cubic specialization, with the exact database dependency -/
open Finset
open scoped Classical
namespace SmallRoots
@[expose] public section

/-- External integral-point list for the equation of 216.a1.
Only the implication for nonnegative Y is needed here. -/
def cubicList : Prop :=
  ∀ Z Y : ℤ, 0≤Y → Y^2=Z^3-12*Z+20 →
  (Z,Y) ∈ ({(-4,2),(-2,6),(1,3),(2,2),(4,6),(10,30),(22,102),(89,839)} : Finset (ℤ × ℤ))

end
public section
variable {n X : ℕ}

theorem cubic_curve {x : ℕ} (h : curve 3 n x) :
    (6*(2*(n:ℤ)+1))^2 = (2*(x:ℤ))^3-12*(2*x)+20 := by
  unfold curve at h
  norm_num [dickson] at h
  linear_combination 4*h

theorem cube_witness (h : n=2 ∨ n=8) : ∃ w, fieldUnit (sf (D n)) w ∧ w^3=U n := by
  rcases h with rfl|rfl
  · exact curve_power (by decide) (by decide) (by decide : 3≤5) (by unfold curve;decide)
  exact curve_power (by decide) (by decide) (by decide : 3≤11) (by unfold curve;decide)

theorem cubes (h : cubicList) :
    n ∈ powers 3 X ↔ n≤X ∧ (n=2 ∨ n=8) := by
  constructor
  · intro hn
    obtain ⟨_,hx,x,he,hc⟩ := (odd_iff (by decide : Odd 3)).mp hn
    have hu := h (2*x) (6*(2*n+1)) (by omega) (cubic_curve hc)
    simp only [mem_insert,mem_singleton,Prod.mk.injEq] at hu
    exact ⟨hx,by omega⟩
  rintro ⟨hx,he⟩
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hx⟩,cube_witness he⟩

end
end SmallRoots
