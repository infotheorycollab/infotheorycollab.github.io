module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Construct

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Finset Polynomial Module
variable {F : Type*} [Field F] [Fintype F] {q t m d s : ℕ}

namespace Data
variable (D : Data F q t)

/-- Only weights induced by genuine column multipliers contribute to the maximum. -/
def Realized : Prop := ∃ (v : F → F) (z : F), (∀ x, D.w x = v x^(q+1)) ∧ D.a = z^(q+1)

theorem multiplier_lower (hm : m < q) (hdt : d+t = peak q m)
    (P : F[X]) (hP : P.Monic) (hd : P.natDegree = d)
    (hw : ∀ x, D.w x = P.eval x^(q+1)) (ha : D.a = 1) :
    t+1 ≤ finrank F D.hull + m*m := by
  let T : F[X] →ₗ[F] (↥(active q m) → F) :=
    LinearMap.pi fun i => (lcoeff F i.val).comp (LinearMap.mulLeft F P)
  have he : t+1 ≤ finrank F D.hull + Fintype.card ↥(active q m) := by
    apply D.lower_of_tests T
    intro f hf hz
    apply D.multiplier_hull hm hdt P hd.le hw ha hf
    · exact fun i hi => congrFun hz ⟨i,hi⟩
    · left
      rw [← hd, coeff_natDegree, hP.leadingCoeff]
  rw [Fintype.card_coe] at he
  exact he.trans (Nat.add_le_add_left active_size _)

theorem exceptional_lower (hm : m < q) (hdt : 1+t = peak q m)
    (hw : ∀ x, D.w x = 1) (ha : D.a = 1) :
    t+1 ≤ finrank F D.hull + m*m + 1 := by
  let A := insert t (active q m)
  let T : F[X] →ₗ[F] (↥A → F) := LinearMap.pi fun i => lcoeff F i.val
  have he : t+1 ≤ finrank F D.hull + Fintype.card ↥A := by
    apply D.lower_of_tests T
    intro f hf hz
    apply D.multiplier_hull hm hdt 1 (by simp) (by simp [hw]) ha hf
    · intro i hi
      rw [one_mul]
      exact congrFun hz ⟨i, mem_insert_of_mem hi⟩
    · right
      exact congrFun hz ⟨t, mem_insert_self _ _⟩
  rw [Fintype.card_coe] at he
  have hc : A.card ≤ (active q m).card+1 := card_insert_le _ _
  have := active_size (q := q) (m := m)
  omega

end Data
variable (F) in
def Attains (q t n h : ℕ) : Prop := ∃ D : Data F q t,
  D.Realized ∧ D.length = n ∧ h ≤ finrank F D.hull

variable (F) in
def Exact (q t n h : ℕ) : Prop := Attains F q t n h ∧
  ∀ D : Data F q t, D.Realized → D.length = n → finrank F D.hull ≤ h

variable {p r : ℕ} [Fact p.Prime] [CharP F p]

theorem multiplier_exists (hc : Fintype.card F = (p^r)*(p^r)) (hm : m < p^r)
    (hdt : d+t = peak (p^r) m) (hs : s ≤ d)
    (hex : s = 0 → d ≠ 1) :
    Attains F (p^r) t ((p^r)*(p^r)+1-s) (t+1-m*m) := by
  classical
  have hpeak := peak_lt hm
  obtain ⟨A,_,hA⟩ := Finset.exists_subset_card_eq
    (show s ≤ (univ : Finset F).card by rw [card_univ,hc]; omega)
  obtain ⟨P,hP,hd,hz⟩ := prescribe A (hA.trans_le hs) (by rw [hA]; exact hex)
  let S := univ \ A
  have hS : S.card = (p^r)*(p^r)-s := by
    unfold S
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hc, hA]
  have hv : ∀ x, P.eval x ≠ 0 ↔ x ∈ S := by simp [S,hz]
  let D := ofGRS p r hc S (fun x => P.eval x) 1 hv (show t < S.card by omega)
  have ha : D.a = 1 := one_pow _
  refine ⟨D,⟨fun x => P.eval x,1,fun _ => rfl,rfl⟩,?_,?_⟩
  · rw [Data.length]
    simp only [ha, one_ne_zero, ↓reduceIte]
    change S.card + 1 = _
    omega
  · have := D.multiplier_lower hm hdt P hP hd (fun _ => rfl) ha
    omega

theorem exceptional_exists (hc : Fintype.card F = (p^r)*(p^r)) (hm : m < p^r)
    (hdt : 1+t = peak (p^r) m) :
    Attains F (p^r) t ((p^r)*(p^r)+1) (t+1-m*m-1) := by
  classical
  have hpeak := peak_lt hm
  let D := ofGRS p r hc univ (fun _ => 1) 1 (by simp)
    (show t < (univ : Finset F).card by rw [card_univ,hc]; omega)
  have ha : D.a = 1 := one_pow _
  refine ⟨D,⟨fun _ => 1,1,fun _ => rfl,rfl⟩,?_,?_⟩
  · rw [Data.length]
    simp only [ha, one_ne_zero, ↓reduceIte]
    change (univ : Finset F).card+1 = _
    rw [card_univ,hc]
  · have := D.exceptional_lower hm hdt (fun _ => one_pow _) ha
    omega

end InfoTheory.PaperProofs.MaximalHermitianHullMds
