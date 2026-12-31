module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.SpaceBand
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Filter Topology
variable {q n k s c : ℕ}
variable {F : Type*} [Field F] [Fintype F]
variable {p j r : ℕ} [Fact p.Prime] [CharP F p]

theorem near_space (hc : Fintype.card F = p^r*p^r) (hj : j ≤ r) (he : c = p^j) (hc2 : 2 ≤ c)
    (hq : 8*c ≤ p^r) (hn : c*(n+s) = p^r*p^r) (hs : 4*c*s ≤ p^r*p^r)
    (hk : p^r+1 ≤ k) (hk' : 2*k ≤ n) :
    ∃ m : ℕ, m*p^r ≤ k+s+2*p^r ∧ Attains F (p^r) (k-1) n (k-c*(m*m)) := by
  classical
  let q := p^r
  let b := p^(r-j)
  have hb : c*b = q := by unfold q b;rw [he,← pow_add,Nat.add_sub_of_le hj]
  have hp := (Fact.out : p.Prime).pos
  have hc' : 0 < c := he.symm ▸ pow_pos hp _
  change 8*c ≤ q at hq
  change c*(n+s) = q*q at hn
  change 4*c*s ≤ q*q at hs
  change q+1 ≤ k at hk
  have hq' : 1 < q := by omega
  have hb' : 8 ≤ b := Nat.le_of_mul_le_mul_left (by rw [hb,Nat.mul_comm];exact hq) hc'
  have hb'' : b ≤ q := by
    have h := Nat.mul_le_mul_right b (show 1 ≤ c from hc')
    rw [one_mul,hb] at h
    exact h
  have hn' : n+s = b*q := Nat.eq_of_mul_eq_mul_left hc' (by rw [hn,← Nat.mul_assoc,hb])
  have hs' : 4*s ≤ b*q := Nat.le_of_mul_le_mul_left
    (by rw [← Nat.mul_assoc,← Nat.mul_assoc,c.mul_comm 4,hb];exact hs) hc'
  let m := (k+s)/q+1
  have ha : m*q ≤ k+s+q := by
    unfold m
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) q
  have hm : m < b := by
    have hh := Nat.mul_le_mul_right q hb'
    exact (Nat.lt_of_mul_lt_mul_right (show m*q < b*q by omega))
  have hh : k+s < m*q := (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mp (Nat.lt_succ_self _)
  obtain ⟨V,hV⟩ := space_exists hc hq' hj
  obtain ⟨D,hD,hl,_,hd⟩ := space_lower hq' hc (iterateFrobenius F p r) (fun _ => rfl) hV hb hc2 hb''
    hm hn' (t := k-1) (by omega)
  exact ⟨m,by change m*q ≤ k+s+2*q;omega,D,hD,hl,by omega⟩

variable {Q N S : ℕ → ℕ} {α : ℝ}
variable (K : ℕ → Type*) [∀ i, Field (K i)] [∀ i, Fintype (K i)]

theorem space_limit (hc2 : 2 ≤ c) (hq : Tendsto Q atTop atTop)
    (hfield : ∀ i, ∃ p r j : ℕ, p.Prime ∧ CharP (K i) p ∧ Q i = p^r ∧ c = p^j ∧ j ≤ r ∧
      Fintype.card (K i) = Q i * Q i)
    (hs : Tendsto (fun i => (S i:ℝ)/(Q i * (Q i:ℝ))) atTop (𝓝 0))
    (hl : ∀ i, c*(N i+S i) = Q i*Q i)
    (ha : 0 < α) (ha' : α ≤ 1/2) :
    Tendsto (fun i => (maximum (K i) (Q i) ⌊α*N i⌋₊ (N i):ℝ)/N i) atTop
      (𝓝 (α*(1-α))) := by
  have hc : 0 < c := by omega
  have hn := scale_limit hc hq hs 0 (N := N) (by simpa using hl)
  apply limit_from_construction K hc hq hs hn ha ha'
  filter_upwards [hq.eventually (eventually_ge_atTop (8*c)),
    hs.eventually (gt_mem_nhds (show (0:ℝ) < 1/(4*c) by positivity))] with i hqi hsi
  have hp : 0 < Q i := by omega
  have hsi' : 4*c*S i ≤ Q i * Q i := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm] at hsi
    exact_mod_cast hsi.le
  obtain ⟨p,r,j,hp',hchar,he,he',hj,hcard⟩ := hfield i
  have : Fact p.Prime := ⟨hp'⟩
  intro k hk hn'
  have hi := hl i
  rw [he] at hqi hcard hi hsi' hk ⊢
  exact near_space hcard hj he' hc2 hqi hi hsi' hk hn'
end InfoTheory.PaperProofs.MaximalHermitianHullMds
