module

public import SmallRoots.Local

/-! # The four forbidden classes and a uniform prime-square tail -/
open Finset
open scoped Classical
namespace SmallRoots
public section
variable {n p z : ℕ}

theorem four_classes (hp : p.Prime) (hl : 5≤p) :
    let a := (p^2-1)/3
    {n ∈ range (p^2) | p^2∣D n} = ({0,a,2*a,3*a}:Finset ℕ) := by
  let a := (p^2-1)/3
  have hc : (p^2).Coprime 3 :=
    ((Nat.coprime_primes hp Nat.prime_three).mpr (by omega)).pow_left _
  have hx : p^2%3=1 := by
    have hh : ¬3∣p := Nat.prime_three.coprime_iff_not_dvd.mp
      ((Nat.coprime_primes Nat.prime_three hp).mpr (by omega))
    rw [Nat.dvd_iff_mod_eq_zero] at hh
    rw [Nat.pow_mod]
    rcases (by omega : p%3=1 ∨ p%3=2) with h|h <;> rw [h]
  have he : 3*a+1=p^2 := by unfold a;omega
  have hp' : 0<p^2 := by positivity
  have hh (n m b : ℕ) (hn : n<p^2) (hm : m<p^2) (hb : p^2∣3*m+b) (hd : p^2∣3*n+b) :
      n=m := by
    have h := (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr hb).symm
    exact (Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.add_right_cancel' b h)).eq_of_lt_of_lt hn hm
  have hd : p^2∣3*a+1 := he ▸ dvd_refl _
  have hf : p^2∣3*(2*a)+2 := ⟨2,by omega⟩
  change _ = ({0,a,2*a,3*a}:Finset ℕ)
  ext n
  simp only [mem_filter,mem_range,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hn,hs⟩
    rcases one_column hp hl hs with h|h|h|h
    · exact Or.inl (Nat.eq_zero_of_dvd_of_lt h hn)
    · have h' := Nat.le_of_dvd (by omega : 0<n+1) h
      omega
    · exact Or.inr (Or.inl (hh _ _ _ hn (by omega) hd h))
    exact Or.inr (Or.inr (Or.inl (hh _ _ _ hn (by omega) hf h)))
  rintro (rfl|rfl|rfl|rfl)
  · simp [D,hp']
  · exact ⟨by omega,dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _⟩
  · exact ⟨by omega,dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hf _) _⟩
  exact ⟨by omega,dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _⟩

theorem four_count (hp : p.Prime) (hl : 5≤p) :
    #{n ∈ range (p^2) | p^2∣D n} = 4 := by
  rw [four_classes hp hl]
  have h : 0<(p^2-1)/3 := by
    have : 25≤p^2 := by nlinarith
    omega
  rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,card_singleton]
    <;> simp only [mem_insert,mem_singleton] <;> omega

theorem sector_tail (X : ℕ) (hz : 3≤z) :
    #{n ∈ Icc 1 X | ∃ p : ℕ, p.Prime ∧ z<p ∧ p^2∣D n} ≤ (8*X+4)/z := by
  have h₀ : 0<z := by omega
  have h1 := square_tail (S:=Icc 1 X) (H:=X) (fun n => n) (fun _ _ h => h)
    (fun _ h => mem_Icc.mp h) h₀
  have h2 := square_tail (S:=Icc 1 X) (H:=X+1) (fun n => n+1)
    (fun _ _ h => Nat.add_right_cancel h) (fun n h => by have := mem_Icc.mp h;omega) h₀
  have h3 := square_tail (S:=Icc 1 X) (H:=3*X+1) (fun n => 3*n+1)
    (by intro a b h;dsimp only at h;omega) (fun n h => by have := mem_Icc.mp h;omega) h₀
  have h4 := square_tail (S:=Icc 1 X) (H:=3*X+2) (fun n => 3*n+2)
    (by intro a b h;dsimp only at h;omega) (fun n h => by have := mem_Icc.mp h;omega) h₀
  have hb : X/z+((X+1)/z+((3*X+1)/z+(3*X+2)/z))≤(8*X+4)/z := by
    rw [Nat.le_div_iff_mul_le h₀,add_mul,add_mul,add_mul]
    linarith [Nat.div_mul_le_self X z,Nat.div_mul_le_self (X+1) z,
      Nat.div_mul_le_self (3*X+1) z,Nat.div_mul_le_self (3*X+2) z]
  refine le_trans ?_ hb
  refine (card_le_card ?_).trans ((card_union_le _ _).trans (Nat.add_le_add h1
    ((card_union_le _ _).trans (Nat.add_le_add h2 ((card_union_le _ _).trans
      (Nat.add_le_add h3 h4))))))
  intro n hn
  obtain ⟨hn,p,hp,hz',hd⟩ := mem_filter.mp hn
  have hp' : p≠4 := by rintro rfl;exact absurd hp (by decide)
  rcases one_column hp (by omega) hd with h|h|h|h
  · exact mem_union_left _ (mem_filter.mpr ⟨hn,p,hz',h⟩)
  · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hn,p,hz',h⟩))
  · exact mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hn,p,hz',h⟩)))
  exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hn,p,hz',h⟩)))

end
end SmallRoots
