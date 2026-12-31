module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Constant
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.RankOne

@[expose] public section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Module
variable {F : Type*} [Field F] [Fintype F] {q t m : ℕ}
variable {p r : ℕ} [Fact p.Prime] [CharP F p]

theorem transition (hc : Fintype.card F = (p^r)*(p^r)) (hq : 3 ≤ p^r)
    (hm : 1 ≤ m) (hm' : 2*m < p^r) (ht : t+m+2 = m*p^r+p^r) :
    Exact F (p^r) t (p^r*p^r+1) (t+1-m*m-1) := by
  have hdt : 1+t = peak (p^r) m := by unfold peak; omega
  refine ⟨exceptional_exists hc (by omega) hdt,fun D _ hn => ?_⟩
  by_contra! he
  by_cases h : p^r = 3
  · have hm1 : m = 1 := by omega
    rw [h,hm1] at ht
    rw [hm1] at he
    have hh := D.rank_necessary (by omega) (by omega)
    exact hh.2.2 hn (by omega)
  obtain ⟨c,hc',hw⟩ := D.forced (by omega) hm hm' ht hn (by omega)
  have := D.constant_upper (by omega) hm' ht hn hc' hw
  omega

end InfoTheory.PaperProofs.MaximalHermitianHullMds
