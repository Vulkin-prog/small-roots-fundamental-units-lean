module

public import SmallRoots.Periodic

/-! # Exact finite products of the local densities -/
open Finset Filter
open scoped Classical Topology
noncomputable section
namespace SmallRoots
@[expose] public section

/-- Admissible large primes. -/
def large (p : ℕ) := p.Prime ∧ 5≤p

/-- Modulus for the finite sieve. -/
def period (S : Finset ℕ) := 144 * ∏ p ∈ S, p^2

/-- Test obtained by restricting the large-prime conditions to S. -/
def sift (S : Finset ℕ) (n : ℕ) :=
  (¬16∣D n ∧ ¬9∣D n) ∧ ∀ p ∈ S, ¬p^2∣D n

/-- Large primes retained through a finite threshold. -/
def primesTo (z : ℕ) := (range (z+1)).filter large

/-- Local density multiplied over the finite prime range. -/
def productTo (z : ℕ) :=
  (7/18:ℝ)*∏ p ∈ primesTo z, (1-4/(p:ℝ)^2)

end
public section
variable {M p : ℕ} {S : Finset ℕ}

theorem hits_code (M : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    hits M P=#{n ∈ range M | P n} := by unfold hits;congr 1;ext;simp

theorem hits_base : hits 144 (sift ∅) = 56 := by
  rw [hits_iff (Q:=fun n => (¬16∣D n ∧ ¬9∣D n)) (by simp [sift]),hits_code]
  decide +kernel

theorem hits_prime (hp : large p) : hits (p^2) (fun n => ¬p^2∣D n)=p^2-4 := by
  rw [hits_code]
  have hh := card_filter_add_card_filter_not (s:=range (p^2)) (fun n => p^2∣D n)
  rw [card_range,four_count hp.1 hp.2] at hh
  omega

theorem D_mod (d : ℕ) (hd : d∣M) : periodic M (fun n => ¬d∣D n) := by
  intro a b hab
  have he : D a ≡ D b [MOD M] := (hab.mul (hab.add_right 1)).mul
    (((hab.mul_left 3).add_right 1).mul ((hab.mul_left 3).add_right 2))
  exact not_congr (he.dvd_iff hd)

theorem sift_period (S : Finset ℕ) : periodic (period S) (sift S) := by
  intro a b he
  refine and_congr (and_congr (D_mod 16 (dvd_mul_of_dvd_left (by decide : 16∣144) _) _ _ he)
    (D_mod 9 (dvd_mul_of_dvd_left (by decide : 9∣144) _) _ _ he)) ?_
  exact forall_congr' (fun p => forall_congr' (fun hp =>
    D_mod _ (dvd_mul_of_dvd_right (dvd_prod_of_mem (fun q : ℕ => q^2) hp) _) _ _ he))

theorem period_positive (hs : ∀ p ∈ S, large p) : 0<period S :=
  Nat.mul_pos (by decide) (prod_pos fun p hp => pow_pos (hs p hp).1.pos _)

theorem coprime_period (hs : ∀ a ∈ S, large a) (hp : large p) (h : p∉S) :
    (p^2).Coprime (period S) := by
  have hc : p.Coprime 2 := (Nat.coprime_primes hp.1 Nat.prime_two).mpr (by have := hp.2;omega)
  have he : p.Coprime 3 := (Nat.coprime_primes hp.1 Nat.prime_three).mpr (by have := hp.2;omega)
  refine (Nat.coprime_mul_iff_right.mpr ⟨?_,Nat.coprime_prod_right_iff.mpr ?_⟩).pow_left 2
  · rw [show 144=2^4*3^2 by decide,Nat.coprime_mul_iff_right]
    exact ⟨hc.pow_right _,he.pow_right _⟩
  intro a ha
  exact ((Nat.coprime_primes hp.1 (hs a ha).1).mpr (fun e => h (e ▸ ha))).pow_right _

theorem count_product (hs : ∀ p ∈ S, large p) :
    hits (period S) (sift S) = 56 * ∏ p ∈ S, (p^2-4) := by
  induction S using Finset.induction_on with
  | empty => simpa [period] using hits_base
  | @insert p S h ih =>
    have hp := hs p (mem_insert_self _ _)
    have ht (a) (ha : a ∈ S) := hs a (mem_insert_of_mem ha)
    have he : period (insert p S)=p^2*period S := by unfold period;rw [prod_insert h];ring
    have hh (n) : sift (insert p S) n ↔ ¬p^2∣D n ∧ sift S n := by
      simp only [sift,forall_mem_insert];tauto
    rw [he,hits_iff hh,hits_crt (pow_pos hp.1.pos _) (period_positive ht)
      (coprime_period ht hp h) (D_mod _ (dvd_refl _)) (sift_period S),hits_prime hp,ih ht,
      prod_insert h]
    ring

theorem through_large (z : ℕ) : ∀ p ∈ primesTo z, large p := fun _ h => (mem_filter.mp h).2

theorem density_product (z : ℕ) :
    (hits (period (primesTo z)) (sift (primesTo z)):ℝ)/period (primesTo z)=productTo z := by
  rw [count_product (through_large z)]
  unfold period productTo
  push_cast
  rw [mul_div_mul_comm,←prod_div_distrib,show (56:ℝ)/144=7/18 by norm_num]
  congr 1
  apply prod_congr rfl
  intro p hp
  have hh := (through_large z p hp).2
  rw [Nat.cast_sub (by nlinarith : 4≤p^2)]
  push_cast
  field_simp

theorem sift_count (z X : ℕ) :
    hits (X+1) (sift (primesTo z)) = #{n ∈ Icc 1 X | passes z n} := by
  unfold hits
  congr 1
  ext n
  rw [mem_filter,mem_filter,mem_range,mem_Icc]
  by_cases hn : n=0
  · subst n;simp [sift,D]
  simp only [sift,passes,primesTo,large,mem_filter,mem_range]
  constructor
  · rintro ⟨h,⟨h1,h2⟩,h3⟩
    exact ⟨⟨by omega,by omega⟩,h1,h2,fun p hp hl hz => h3 p ⟨by omega,hp,hl⟩⟩
  rintro ⟨⟨_,h⟩,h1,h2,h3⟩
  exact ⟨by omega,⟨h1,h2⟩,fun p hp => h3 p hp.2.1 hp.2.2 (by have := hp.1;omega)⟩

end
end SmallRoots
end
