module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Code
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Polynomial Finset Module
variable {F : Type*} [Field F] {q t : ℕ}

theorem cancel_degree {f g : F[X]} (h : f.natDegree = g.natDegree) (hg : g ≠ 0)
    (hn : f - (f.leadingCoeff / g.leadingCoeff) • g ≠ 0) :
    (f - (f.leadingCoeff / g.leadingCoeff) • g).natDegree < f.natDegree := by
  refine lt_of_le_of_ne ((natDegree_sub_le _ _).trans
    (max_le le_rfl ((natDegree_smul_le _ _).trans h.ge))) ?_
  intro he
  apply leadingCoeff_ne_zero.mpr hn
  rw [← coeff_natDegree, he, coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    coeff_natDegree, h, coeff_natDegree, div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hg), sub_self]

theorem span_by_degrees (H : Submodule F F[X]) (B : Finset F[X])
    (hB : ∀ f ∈ B, f ∈ H)
    (hc : ∀ f ∈ H, f ≠ 0 → ∃ g ∈ B, g ≠ 0 ∧ f.natDegree = g.natDegree) :
    finrank F H ≤ B.card := by
  let U := Submodule.span F (B : Set F[X])
  have he : H = U := by
    refine le_antisymm ?_ (Submodule.span_le.mpr fun _ h => hB _ h)
    intro f
    induction f using WellFounded.induction (measure (fun f : F[X] => f.natDegree)).wf with
    | h f ih =>
      intro hf
      by_cases hn : f = 0
      · rw [hn]; exact U.zero_mem
      obtain ⟨g,hg,hg',he⟩ := hc f hf hn
      let c := f.leadingCoeff / g.leadingCoeff
      have hc' : c • g ∈ U := U.smul_mem c (Submodule.subset_span hg)
      have hd : f - c • g ∈ U := by
        by_cases hz : f - c • g = 0
        · rw [hz]; exact U.zero_mem
        exact ih _ (cancel_degree he hg' hz) (H.sub_mem hf (H.smul_mem _ (hB _ hg)))
      exact (sub_add_cancel f (c • g)) ▸ U.add_mem hd hc'
  rw [he]
  exact finrank_span_finset_le_card B

namespace Data
variable [Fintype F] (D : Data F q t)

def hull : Submodule F F[X] where
  carrier := { f | D.InHull f }
  zero_mem' := by
    refine ⟨by simp, fun j _ => ?_⟩
    simp [test]
  add_mem' := by
    intro f g hf hg
    change D.InHull f at hf
    change D.InHull g at hg
    have hd := (natDegree_add_le f g).trans (max_le hf.1 hg.1)
    apply (D.hull_iff hd).mpr
    obtain ⟨af,bf⟩ := (D.hull_iff hf.1).mp hf
    obtain ⟨ag,bg⟩ := (D.hull_iff hg.1).mp hg
    rw [D.phi_add, coeff_add, bf, bg, coeff_add, ← D.power, ← D.power, ← D.power, map_add, mul_add]
    exact ⟨(natDegree_add_le _ _).trans (max_le af ag), rfl⟩
  smul_mem' := by
    intro c f hf
    change D.InHull f at hf
    apply (D.hull_iff ((natDegree_smul_le c f).trans hf.1)).mpr
    obtain ⟨af,bf⟩ := (D.hull_iff hf.1).mp hf
    rw [D.phi_smul]
    refine ⟨(natDegree_smul_le _ _).trans af, ?_⟩
    simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, bf, mul_pow, mul_left_comm]

def Minimal (f : F[X]) : Prop := D.InHull f ∧ f ≠ 0 ∧
  ∀ g : F[X], D.InHull g → g ≠ 0 → g.natDegree = f.natDegree →
    (D.phi f).natDegree ≤ (D.phi g).natDegree

theorem minimal_exists {d : ℕ} (hd : ∃ f, D.InHull f ∧ f ≠ 0 ∧ f.natDegree = d) :
    ∃ f, D.Minimal f ∧ f.natDegree = d := by
  classical
  let R := fun n => ∃ f, D.InHull f ∧ f ≠ 0 ∧ f.natDegree = d ∧ (D.phi f).natDegree = n
  have hr : ∃ n, R n := by
    obtain ⟨f,hf,hn,he⟩ := hd
    exact ⟨_, f,hf,hn,he,rfl⟩
  obtain ⟨f,hf,hn,he,hm⟩ := Nat.find_spec hr
  refine ⟨f, ⟨hf,hn,fun g hg hg' he' => ?_⟩, he⟩
  rw [hm]
  exact Nat.find_min' hr ⟨g,hg,hg',he'.trans he,rfl⟩

theorem minimal_distinct {f g : F[X]} (hf : D.Minimal f) (hg : D.Minimal g)
    (h : g.natDegree < f.natDegree) : (D.phi f).natDegree ≠ (D.phi g).natDegree := by
  intro he
  let r := (D.phi f).leadingCoeff / (D.phi g).leadingCoeff
  let c := (-r)^q
  have hc : c^q = -r := by rw [show c = (-r)^q from rfl, ← pow_mul, ← D.card, FiniteField.pow_card]
  let u := f + c • g
  have hu : D.InHull u := D.hull.add_mem hf.1 (D.hull.smul_mem c hg.1)
  have hd : u.natDegree = f.natDegree :=
    natDegree_add_eq_left_of_natDegree_lt ((natDegree_smul_le _ _).trans_lt h)
  have hn : u ≠ 0 := ne_zero_of_natDegree_gt (show 0 < u.natDegree by omega)
  have he' : D.phi u = D.phi f - r • D.phi g := by
    rw [show u = f+c • g from rfl, phi_add, phi_smul, hc, neg_smul, sub_eq_add_neg]
  have hl := hf.2.2 u hu hn hd
  have hn' := D.phi_ne hu.1 hn
  rw [he'] at hl hn'
  exact hl.not_gt (cancel_degree he (D.phi_ne hg.1.1 hg.2.1) hn')


theorem representatives :
    ∃ B : Finset F[X], B.card = finrank F D.hull ∧ (∀ f ∈ B, D.Minimal f) ∧
      Set.InjOn (fun f : F[X] => f.natDegree) ↑B ∧ Set.InjOn (fun f => (D.phi f).natDegree) ↑B := by
  classical
  let A := (range (t+1)).filter fun d => ∃ f, D.InHull f ∧ f ≠ 0 ∧ f.natDegree = d
  have hA : ∀ d ∈ A, ∃ f, D.Minimal f ∧ f.natDegree = d :=
    fun d hd => D.minimal_exists (mem_filter.mp hd).2
  choose! b hb using hA
  let U := A.image b
  have hU : ∀ f ∈ U, D.Minimal f := by
    intro f hf
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hf
    exact (hb d hd).1
  have hdim : finrank F D.hull ≤ U.card := by
    apply span_by_degrees _ _ (fun f hf => (hU f hf).1)
    intro f hf hn
    change D.InHull f at hf
    have hm : f.natDegree ∈ A :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hf.1), f, hf, hn, rfl⟩
    exact ⟨_, mem_image_of_mem b hm, (hb _ hm).1.2.1, (hb _ hm).2.symm⟩
  obtain ⟨B,hB,he⟩ := Finset.exists_subset_card_eq hdim
  have hinj : Set.InjOn (fun f : F[X] => f.natDegree) ↑B := by
    intro f hf g hg e
    obtain ⟨d,hd,rfl⟩ := mem_image.mp (hB hf)
    obtain ⟨d',hd',rfl⟩ := mem_image.mp (hB hg)
    exact congrArg b (((hb _ hd).2.symm.trans e).trans (hb _ hd').2)
  refine ⟨B,he,fun f hf => hU f (hB hf),hinj,?_⟩
  intro f hf g hg e
  obtain h|h|h := lt_trichotomy f.natDegree g.natDegree
  · exact (D.minimal_distinct (hU g (hB hg)) (hU f (hB hf)) h e.symm).elim
  · exact hinj hf hg h
  · exact (D.minimal_distinct (hU f (hB hf)) (hU g (hB hg)) h e).elim

end Data
end InfoTheory.PaperProofs.MaximalHermitianHullMds
