import OMAReductions.R_oeis_a225868_R1
import Mathlib.Tactic.NormNum.Prime

/-!
# Two further primality restrictions on the remaining prime cubes

Write `q = 60*t+61` and `m = q^3-2`. At shift ten the factorization is
`m+10 = 9*A*B`, where `A=(q+2)/3` and `B=(q^2-2*q+4)/3` both end in `1`.
Project desk note 662381 by @perturbedmuffin identified the three divisors `A,B,A*B`.
They exhaust the available divisors ending in `1` when `m` belongs to the sequence.
Multiplying suitable divisors by powers of three proves that `B` is prime and
that `A` is either prime or three times a prime. The two residual cases still
ask whether a prime with these restricted factorizations can be in the sequence.
-/

-- Credit: @Dcz000
namespace OMA.R_oeis_a225868_R1_H2_R1

open OMA.S_oeis_a225868

private theorem shift_ten (t : ℕ) (hm : InSeq ((60*t+61)^3-2)) :
    let a := 20*t+21
    let b := 1200*t^2+2400*t+1201
    ∀ d : ℕ, d∣9*a*b → 1<d → d%10=1 → d=a ∨ d=b ∨ d=a*b := by
  let m := (60*t+61)^3-2
  let a := 20*t+21
  let b := 1200*t^2+2400*t+1201
  have hex : m = 216000*t^3+658800*t^2+669780*t+226979 := by
    have he : (60*t+61)^3 = 216000*t^3+658800*t^2+669780*t+226981 := by ring
    dsimp [m]; omega
  have hfac : m+10 = 9*a*b := by rw [hex]; dsimp [a,b]; ring
  have ha : 1 < a := by dsimp [a]; omega
  have hb : a < b := by dsimp [a,b]; omega
  have hab : b < a*b := by simpa using Nat.mul_lt_mul_of_pos_right ha (by omega : 0<b)
  have ham : a%10=1 := by dsimp [a]; omega
  have hbm : b%10=1 := by dsimp [b]; omega
  have hboth : (a*b)%10=1 := by rw [Nat.mul_mod,ham,hbm]
  let s : Finset ℕ := {a,b,a*b}
  let ds := (m+10).divisors.filter (fun d => 1<d ∧ 10∣m+d)
  have mem (d : ℕ) (hd : d∣9*a*b) (h1 : 1<d) (h10 : d%10=1) : d∈ds := by
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨hfac ▸ hd, by omega⟩, h1, ?_⟩
    omega
  have hsub : s ⊆ ds := by
    intro d hd
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact mem _ ⟨9*b,by ring⟩ ha ham
    · exact mem _ ⟨9*a,by ring⟩ (by omega) hbm
    · exact mem _ ⟨9,by ring⟩ (by omega) hboth
  have hcard : s.card = 3 := by simp [s,ne_of_lt hb,ne_of_lt hab,ne_of_lt (hb.trans hab)]
  have hk : 10∈Finset.Icc 2 ((m-2)/2) := by rw [hex]; simp; omega
  have hcount : ds.card ≤ 3 := (Finset.le_sup (f:=cnt m) hk).trans_eq hm
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  change ∀ d : ℕ, d∣9*a*b → 1<d → d%10=1 → d=a ∨ d=b ∨ d=a*b
  intro d hd h1 h10
  have hds : d∈s := by rw [heq]; exact mem d hd h1 h10
  simpa [s] using hds

/-- If a product ends in `1` or `7`, one of its factors ends in `1`, `7`, or `9`.
That factor can be made to end in `1` by multiplying it by `1`, `3`, or `9`. -/
private theorem scaled_factor {n : ℕ} (hn : 2 ≤ n) (hn10 : n%10=1 ∨ n%10=7) (hc : ¬n.Prime) :
    ∃ u r : ℕ, u∣n ∧ 1<u ∧ u<n ∧ (r=1 ∨ r=3 ∨ r=9) ∧ (r*u)%10=1 := by
  obtain ⟨x,hx,hx1,hxn⟩ := Nat.exists_dvd_of_not_prime2 hn hc
  obtain ⟨y,hxy⟩ := hx
  have hy1 : 1 < y := by
    by_contra! hh
    rcases (show y=0 ∨ y=1 by omega) with rfl | rfl <;> simp_all
  have hyn : y<n := by rw [hxy]; simpa using Nat.mul_lt_mul_of_pos_right hx1 (by omega : 0<y)
  have table : ∀ i j : Fin 10, (i.val*j.val)%10=1 ∨ (i.val*j.val)%10=7 →
      (i.val=1 ∨ i.val=7 ∨ i.val=9) ∨ (j.val=1 ∨ j.val=7 ∨ j.val=9) := by decide
  have digits := table ⟨x%10,Nat.mod_lt _ (by decide)⟩ ⟨y%10,Nat.mod_lt _ (by decide)⟩
    (by simpa [hxy] using hn10)
  obtain ⟨u,hu,hu1,hub,hd⟩ : ∃ u : ℕ, u∣n ∧ 1<u ∧ u<n ∧ (u%10=1 ∨ u%10=7 ∨ u%10=9) := by
    rcases digits with hx | hy
    · exact ⟨x,⟨y,hxy⟩,hx1,hxn,hx⟩
    · exact ⟨y,⟨x,by rw [hxy]; ring⟩,hy1,hyn,hy⟩
  rcases hd with h1 | h7 | h9
  · exact ⟨u,1,hu,hu1,hub,Or.inl rfl,by simpa using h1⟩
  · exact ⟨u,3,hu,hu1,hub,Or.inr (Or.inl rfl),by rw [Nat.mul_mod,h7]⟩
  · exact ⟨u,9,hu,hu1,hub,Or.inr (Or.inr rfl),by rw [Nat.mul_mod,h9]⟩

private theorem second_prime (t : ℕ) (hm : InSeq ((60*t+61)^3-2)) :
    (1200*t^2+2400*t+1201).Prime := by
  by_cases ht : t=0
  · subst t; norm_num
  have h := shift_ten t hm
  let a := 20*t+21
  let b := 1200*t^2+2400*t+1201
  have ha : 36<a := by dsimp [a]; omega
  have hb : 2≤b := by dsimp [b]; omega
  have hb10 : b%10=1 := by dsimp [b]; omega
  have hb3 : b%3=1 := by dsimp [b]; omega
  by_contra hc
  obtain ⟨u,r,hu,hu1,hub,hsmall,hrm⟩ := scaled_factor hb (Or.inl hb10) hc
  have hrdiv : r∣9 := by rcases hsmall with rfl|rfl|rfl <;> decide
  have hd : r*u ∣ 9*a*b := (Nat.mul_dvd_mul hrdiv hu).trans ⟨a,by ring⟩
  have h1 : 1<r*u := hu1.trans_le (Nat.le_mul_of_pos_left u (by omega))
  have hnot : ¬ a ∣ r*u := by
    intro bad
    have hmore := bad.trans (Nat.mul_dvd_mul_left r hu)
    have he : r*b = a*(r*(60*t+57))+4*r := by dsimp [a,b]; ring
    rw [he] at hmore
    have hd4 := (Nat.dvd_add_iff_right (dvd_mul_right a (r*(60*t+57)))).mpr hmore
    have hle := Nat.le_of_dvd (by omega : 0<4*r) hd4
    omega
  rcases h (r*u) hd h1 hrm with ha' | hb' | hab'
  · exact hnot (by rw [ha'])
  · change r*u=b at hb'
    rcases hsmall with rfl|rfl|rfl <;> omega
  · exact hnot (by rw [hab']; exact dvd_mul_right _ _)

private theorem first_cases (t : ℕ) (h30 : (30*t+31).Prime)
    (hm : InSeq ((60*t+61)^3-2)) :
    (20*t+21).Prime ∨ ∃ p : ℕ, p.Prime ∧ 20*t+21=3*p := by
  have h := shift_ten t hm
  let a := 20*t+21
  let b := 1200*t^2+2400*t+1201
  have ha : 1<a := by dsimp [a]; omega
  have ham : a%10=1 := by dsimp [a]; omega
  have hgap : 9*a < b := by dsimp [a,b]; omega
  have hab : b ≤ a*b := Nat.le_mul_of_pos_left b (by omega)
  have forced (d : ℕ) (hd : d∣9*a) (h1 : 1<d) (hr : d%10=1) : d=a := by
    have hdle := Nat.le_of_dvd (by omega : 0<9*a) hd
    have hh := h d (hd.trans (dvd_mul_right (9*a) b)) h1 hr
    change d=a ∨ d=b ∨ d=a*b at hh
    omega
  have h9 : ¬9∣a := by
    intro h9
    have h81 : 81=a := forced 81 (Nat.mul_dvd_mul_left 9 h9) (by decide) (by decide)
    have ht : t=3 := by dsimp [a] at h81; omega
    subst t
    exact (by decide : ¬Nat.Prime 121) h30
  by_cases h3 : 3∣a
  · obtain ⟨p,hp⟩ := h3
    refine Or.inr ⟨p,?_,hp⟩
    have hp2 : 2≤p := by dsimp [a] at hp; omega
    have hp10 : p%10=7 := by omega
    by_contra hc
    obtain ⟨u,r,hu,hu1,hup,hr,hrm⟩ := scaled_factor hp2 (Or.inr hp10) hc
    have hrdiv : r∣27 := by rcases hr with rfl|rfl|rfl <;> decide
    have hd : r*u ∣ 9*a := by rw [hp]; convert Nat.mul_dvd_mul hrdiv hu using 1; ring
    have he := forced (r*u) hd (hu1.trans_le (Nat.le_mul_of_pos_left _ (by omega))) hrm
    rcases hr with rfl|rfl|rfl <;> omega
  · left
    by_contra hc
    obtain ⟨u,r,hu,hu1,hua,hsmall,hrm⟩ := scaled_factor (by omega : 2≤a) (Or.inl ham) hc
    have hrdiv : r∣9 := by rcases hsmall with rfl|rfl|rfl <;> decide
    have he := forced (r*u) (Nat.mul_dvd_mul hrdiv hu)
      (hu1.trans_le (Nat.le_mul_of_pos_left _ (by omega))) hrm
    rcases hsmall with rfl|rfl|rfl <;> omega

def H1 : Prop := ∀ t : ℕ, (30*t+31).Prime → (60*t+61).Prime →
  (3600*t^2+7260*t+3661).Prime → ((60*t+61)^3-2).Prime →
  (20*t+21).Prime → (1200*t^2+2400*t+1201).Prime → ¬ InSeq ((60*t+61)^3-2)

def H2 : Prop := ∀ t : ℕ, (30*t+31).Prime → (60*t+61).Prime →
  (3600*t^2+7260*t+3661).Prime → ((60*t+61)^3-2).Prime →
  (∃ p : ℕ, p.Prime ∧ 20*t+21=3*p) → (1200*t^2+2400*t+1201).Prime → ¬ InSeq ((60*t+61)^3-2)

theorem main : H1 → H2 → OMA.R_oeis_a225868_R1.H2 := by
  intro h1 h2 t h30 h60 hquad hcube hm
  have hb := second_prime t hm
  rcases first_cases t h30 hm with ha | ha
  · exact h1 t h30 h60 hquad hcube ha hb hm
  · exact h2 t h30 h60 hquad hcube ha hb hm

end OMA.R_oeis_a225868_R1_H2_R1
