module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Bands

@[expose] public section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Module
variable {F : Type*} [Field F] [Fintype F] {q t m d s : ℕ}
variable {p r : ℕ} [Fact p.Prime] [CharP F p]

theorem exact_of_attains (hq : 3 ≤ q) (hk : q+1 ≤ t+1)
    {n : ℕ} (hn : 2*(t+1) ≤ n)
    {b : ℕ} (he : t+1 = m*q+b) (hb : b < q) (hl : m-1 ≤ b)
    (ha : Attains F q t n (t+1-m*m)) :
    Exact F q t n (t+1-m*m) := by
  refine ⟨ha,fun D _ hd => ?_⟩
  have h := D.quadratic hq hk (hd.symm ▸ hn)
  dsimp only at h
  have hq' : 0 < q := by omega
  have hdiv : (t+1)/q = m := by
    rw [he,Nat.add_comm,Nat.add_mul_div_right _ _ hq',Nat.div_eq_of_lt hb,zero_add]
  have hmod : (t+1)%q = b := by
    rw [he,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hb]
  rw [hdiv,hmod] at h
  omega

theorem exact_band (hc : Fintype.card F = (p^r)*(p^r)) (hq : 3 ≤ p^r)
    (hm : 1 ≤ m) (hm' : m ≤ (p^r-1)/2)
    (hk : m*(p^r+1) - (if m ≥ 2 then 1 else 0) ≤ t+1)
    (hd : d+t+1 = (m+1)*p^r-m) (hs : s ≤ d) (hex : s = 0 → d ≠ 1) :
    Exact F (p^r) t ((p^r)*(p^r)+1-s) (t+1-m*m) := by
  have hmul := Nat.mul_le_mul_right (p^r-1) (show 2*m ≤ p^r-1 by omega)
  rw [Nat.mul_sub, Nat.mul_one, Nat.mul_assoc, Nat.sub_mul,one_mul,
    Nat.mul_sub, Nat.mul_one] at hmul
  have hm0 := Nat.mul_le_mul_left m (show 1 ≤ p^r by omega)
  rw [Nat.mul_one] at hm0
  have hm1 := Nat.mul_le_mul_left (p^r) (show 1 ≤ p^r by omega)
  rw [Nat.mul_one] at hm1
  rw [Nat.add_mul,one_mul] at hd
  rw [Nat.mul_add,Nat.mul_one] at hk
  have hdt : d+t = peak (p^r) m := by unfold peak; omega
  have hmin : p^r+1 ≤ t+1 := by
    split at hk
    · have := Nat.mul_le_mul_right (p^r) (show 2 ≤ m by omega)
      omega
    · rw [show m = 1 by omega,one_mul] at hk
      omega
  have hb : m*p^r+(m-1) ≤ t+1 := by split at hk <;> omega
  apply exact_of_attains hq hmin (by omega) (b := t+1-m*p^r) (by omega) (by omega) (by omega)
  exact multiplier_exists hc (by omega) hdt hs hex

theorem half_rate (hc : Fintype.card F = (p^r)*(p^r)) (hq : 3 ≤ p^r)
    (ho : Odd (p^r)) :
    Exact F (p^r) (((p^r)*(p^r)+1)/2-1) ((p^r)*(p^r)+1)
      (((p^r+1)/2)*((p^r+1)/2)) := by
  obtain ⟨m,hm⟩ := ho
  have h1 : m ≥ 1 := by omega
  have h2 : m ≤ (p^r-1)/2 := by omega
  let t := ((p^r)*(p^r)+1)/2-1
  have ht : t = 2*m*m + 2*m := by
    unfold t
    rw [hm]
    ring_nf
    omega
  have h3 : m*(p^r+1) - (if m ≥ 2 then 1 else 0) ≤ t+1 := by
    rw [hm,ht]
    have he : m*(2*m+1+1) = 2*m*m+2*m := by ring
    rw [he]
    omega
  have h4 : 0+t+1 = (m+1)*p^r-m := by
    rw [hm,ht]
    rw [show (m+1)*(2*m+1) = 2*m*m+2*m+1+m by ring]
    omega
  have he : ((p^r+1)/2)*((p^r+1)/2) = t+1-m*m := by
    rw [show (p^r+1)/2 = m+1 by omega,ht,
      show (m+1)*(m+1) = m*m+2*m+1 by ring, Nat.mul_assoc]
    omega
  rw [he]
  exact exact_band hc hq h1 h2 h3 h4 (s := 0) le_rfl (by omega)
end InfoTheory.PaperProofs.MaximalHermitianHullMds
