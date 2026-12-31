module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.DualBand
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Polynomial Module
variable {F : Type*} [Field F] [Fintype F] {q k n s h m : ℕ}

variable (F) in
def maximum (q k n : ℕ) : ℕ := sSup {h : ℕ | Attains F q (k-1) n h}

theorem bounded (F : Type*) [Field F] [Fintype F] (q k n : ℕ) :
    BddAbove {h : ℕ | Attains F q (k-1) n h} := by
  refine ⟨k-1+1, ?_⟩
  rintro h ⟨D,_,_,hh⟩
  have hle : D.hull ≤ degreeLT F (k-1+1) := by
    intro f hf
    rw [mem_degreeLT]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hf.1)
  have h' := hh.trans (Submodule.finrank_mono hle)
  rw [(degreeLTEquiv F (k-1+1)).finrank_eq, finrank_pi,Fintype.card_fin] at h'
  exact h'

theorem Attains.le_max (ha : Attains F q (k-1) n h) : h ≤ maximum F q k n :=
  le_csSup (bounded F q k n) ha

theorem Exact.eq_max (he : Exact F q (k-1) n h) : maximum F q k n = h := by
  refine le_antisymm (csSup_le ⟨_,he.1⟩ ?_) he.1.le_max
  rintro b ⟨D,hD,hlen,hb⟩
  exact hb.trans (he.2 D hD hlen)

theorem max_upper (ha : Attains F q (k-1) n h)
    (hq : 3 ≤ q) (hk : q+1 ≤ k) (hn : 2*k ≤ n) :
    2*n*maximum F q k n < 2*k*(n-k)+3*n*q := by
  have hs : Attains F q (k-1) n (maximum F q k n) :=
    Nat.sSup_mem ⟨_,ha⟩ (bounded F q k n)
  obtain ⟨D,_,hlen,hd⟩ := hs
  have he := D.hyperbolic hq (by omega) (by omega)
  rw [hlen, Nat.sub_add_cancel (by omega : 1 ≤ k)] at he
  exact (Nat.mul_le_mul_left _ hd).trans_lt he

variable {p r : ℕ} [Fact p.Prime] [CharP F p]

theorem near_full (hc : Fintype.card F = p^r*p^r)
    (hq : 8 ≤ p^r) (hn : n+s = p^r*p^r+1) (hs : 4*s ≤ p^r*p^r)
    (hk : p^r+1 ≤ k) (hk' : 2*k ≤ n) :
    ∃ m : ℕ, m*p^r ≤ k+s+2*p^r ∧ Attains F (p^r) (k-1) n (k-m*m) := by
  let q := p^r
  change 8 ≤ q at hq
  change n+s = q*q+1 at hn
  change 4*s ≤ q*q at hs
  change q+1 ≤ k at hk
  let a := (k+s)/(q-1)
  let m := a+1
  have ha : a*(q-1) ≤ k+s := Nat.div_mul_le_self _ _
  have hb : k+s < m*(q-1) := (Nat.div_lt_iff_lt_mul (by omega : 0 < q-1)).mp
    (show (k+s)/(q-1) < m from Nat.lt_succ_self _)
  have he : (q-1)*(q-1)+q+q = q*q+1 := by
    have h : q-1+1 = q := by omega
    have h1 := congrArg (· * q) h
    have h2 := congrArg (· * (q-1)) h
    linarith only [h,h1,h2]
  have hq2 : 8*q ≤ q*q := Nat.mul_le_mul_right _ hq
  have hm0 : a < q-1 :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < q-1)).mpr (by omega)
  have hm : m < q := by unfold m; omega
  have hm' : m*q ≤ k+s+2*q := by
    unfold m at *
    rw [Nat.succ_mul]
    rw [Nat.mul_sub,Nat.mul_one] at ha
    omega
  let d := peak q m - (k-1)
  have hd : d+(k-1) = peak q m ∧ s ≤ d ∧ 2 ≤ d := by
    rw [Nat.mul_sub,Nat.mul_one] at hb
    unfold d peak
    omega
  refine ⟨m,hm',?_⟩
  have hi := multiplier_exists hc hm hd.1 hd.2.1 (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k),show p^r*p^r+1-s = n by change q*q+1-s = n; omega] at hi
  exact hi
end InfoTheory.PaperProofs.MaximalHermitianHullMds
