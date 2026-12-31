module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Threshold
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Transition

@[expose] public section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Finset Polynomial Module
variable {F : Type*} [Field F] [Fintype F] {q t u m k i : ℕ}

theorem Data.full_dual (D : Data F q t) (hR : D.Realized) (hn : D.length = q*q+1)
    (ht : t+u+1 = q*q) :
    Attains F q u (q*q+1) (finrank F D.hull) := by
  classical
  have ha := (D.full_support hn).1
  have hS : D.S.card = q*q := by simpa [Data.length,ha] using hn
  let E : Data F q t := {
    D with
    a := 1
    w := fun x => D.a⁻¹ * D.w x
    support := fun x => by simp [ha,D.support]
    fixed := fun x => by rw [mul_pow,inv_pow,D.fixed,D.infFixed]
    infFixed := one_pow _ }
  have hle : D.hull ≤ E.hull := by
    intro f hf
    refine ⟨hf.1,fun j hj => ?_⟩
    have hh := hf.2 j hj
    have he : E.test f j = D.a⁻¹ * D.test f j := by
      simp only [Data.test,E,mul_add,mul_sum,mul_ite,mul_zero,← mul_assoc,inv_mul_cancel₀ ha]
    rw [he,hh,mul_zero]
  obtain ⟨v,z,hv,hz⟩ := hR
  obtain ⟨A,hA,hs,ha',hd,_⟩ := E.dual_exists (ht.trans hS.symm) rfl
    (fun x => z⁻¹*v x) (fun x => by dsimp [E]; rw [mul_pow,inv_pow,hv,hz])
  exact ⟨A,hA,by simp [Data.length,ha',hs,show E.S.card = q*q from hS],
    (Submodule.finrank_mono hle).trans hd⟩

theorem full_symmetry (ht : t+u+1 = q*q) (h : Exact F q t (q*q+1) m) :
    Exact F q u (q*q+1) m := by
  obtain ⟨⟨D,hD,hn,hd⟩,hs⟩ := h
  obtain ⟨E,hE,he,hf⟩ := D.full_dual hD hn ht
  refine ⟨⟨E,hE,he,hd.trans hf⟩,fun A hA ha => ?_⟩
  obtain ⟨B,hB,hb,hc⟩ := A.full_dual hA ha (show u+t+1 = q*q by omega)
  exact hc.trans (hs B hB hb)

variable {p r : ℕ} [Fact p.Prime] [CharP F p]

theorem band_two (hc : Fintype.card F = p^r*p^r) (hq : 4 ≤ p^r)
    (hk : 2*p^r ≤ k) (hk' : k ≤ 3*p^r-2) :
    Exact F (p^r) (k-1) (p^r*p^r+1) (if k = 3*p^r-3 then k-5 else k-4) := by
  by_cases h : k = 2*p^r
  · rw [ite_eq_right (by omega),h]
    exact threshold hc hq
  by_cases h4 : p^r = 4
  · have hf := threshold hc hq
    have hs := exact_band hc (by omega) (m := 1) (t := 6) (by omega) (by omega)
      (by simp;omega) (d := 0) (by omega) (s := 0) le_rfl (by omega)
    rw [h4] at hf hs ⊢
    rcases show k = 9 ∨ k = 10 by omega with rfl|rfl
    · exact full_symmetry (t := 7) (by decide) hf
    · exact full_symmetry (t := 6) (by decide) hs
  split
  · have ht := transition hc (by omega) (m := 2) (t := k-1) (by omega) (by omega) (by omega)
    convert ht using 1
    omega
  · have ht := exact_band hc (by omega) (m := 2) (t := k-1) (by omega) (by omega)
      (by simp;omega) (d := 3*p^r-2-k) (by omega) (s := 0) (by omega) (by omega)
    convert ht using 1
    omega

/-- The first band and the upper end of the q=7 profile follow by taking
m=1 and m=3, respectively. This also counts the exceptional point. -/
theorem complete_band {d : ℕ} (hc : Fintype.card F = p^r*p^r) (hq : 3 ≤ p^r)
    (hm : 1 ≤ m) (hm' : 2*m < p^r)
    (hk : m*(p^r+1)-(if m ≥ 2 then 1 else 0) ≤ t+1)
    (hd : d+t+1 = (m+1)*p^r-m) :
    Exact F (p^r) t (p^r*p^r+1) (t+1-m*m-(if d=1 then 1 else 0)) := by
  split
  · apply transition hc hq hm hm'
    rw [Nat.add_mul,one_mul] at hd
    omega
  · rw [Nat.sub_zero]
    exact exact_band hc hq hm (by omega) hk hd (s := 0) (by omega) (by omega)
end InfoTheory.PaperProofs.MaximalHermitianHullMds
