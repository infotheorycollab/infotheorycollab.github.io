import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Pair
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

variable {m : ℕ}

def ValidPair (p : Pair m) (b e : Word m) :=
  (b p.val.1 ≠ e p.val.1) ∧ (b p.val.2 ≠ e p.val.2) ∧
    (∀ i, i ≠ p.val.1 → i ≠ p.val.2 → b i = 0 ∧ e i = 0)

lemma pair_entry (p : Pair m) (b e : Word m) :
    (damping.power m).V (b,e) (two p) = if ValidPair p b e then 1/2 else 0 := by
  simp only [Chan.power,Matrix.of_apply]
  by_cases h : ValidPair p b e
  · rw [ite_eq_left h]
    have hx : ∀ i, damping.V (b i,e i) (two p i) =
        (if i = p.val.1 then halfAmp else 1) * (if i = p.val.2 then halfAmp else 1) := by
      intro i
      by_cases hi : i = p.val.1
      · simp [damping,halfEntry,two,hi,h.1,p.property.ne]
      by_cases hj : i = p.val.2
      · simp [damping,halfEntry,two,hj,h.2.1,p.property.ne.symm]
      simp [damping,halfEntry,two,hi,hj,h.2.2 i hi hj]
    simp_rw [hx]
    rw [Finset.prod_mul_distrib,Fintype.prod_ite_eq',Fintype.prod_ite_eq',halfAmp_sq]
  rw [ite_eq_right h]
  by_contra hn
  have he (i) : damping.V (b i,e i) (two p i) ≠ 0 :=
    fun hz => hn (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  apply h
  refine ⟨?_,?_,?_⟩
  · intro hk
    exact he p.val.1 (by simp [damping,halfEntry,two,hk])
  · intro hk
    exact he p.val.2 (by simp [damping,halfEntry,two,hk])
  intro i hi hj
  by_contra hk
  exact he i (by simp [damping,halfEntry,two,hi,hj,hk])

lemma pair_shape (p : Pair m) (b e : Word m) :
    ValidPair p b e ↔
      (b = two p ∧ e = 0) ∨ (b = 0 ∧ e = two p) ∨
      (b = rail p.val.1 ∧ e = rail p.val.2) ∨ (b = rail p.val.2 ∧ e = rail p.val.1) := by
  have hxy := p.property.ne
  constructor
  · rintro ⟨hx,hy,ho⟩
    have alt (x y : Bit) (h : x ≠ y) : (x=0 ∧ y=1) ∨ (x=1 ∧ y=0) := by
      fin_cases x <;> fin_cases y <;> simp_all
    have ex : (b p.val.1 = 0 ∧ e p.val.1 = 1) ∨ (b p.val.1 = 1 ∧ e p.val.1 = 0) := alt _ _ hx
    have ey : (b p.val.2 = 0 ∧ e p.val.2 = 1) ∨ (b p.val.2 = 1 ∧ e p.val.2 = 0) := alt _ _ hy
    rcases ex with hx|hx <;> rcases ey with hy|hy
    all_goals try (guard_hyp hx : b p.val.1 = 0 ∧ e p.val.1 = 1; guard_hyp hy : b p.val.2 = 0 ∧ e p.val.2 = 1; right; left)
    all_goals try (guard_hyp hx : b p.val.1 = 0 ∧ e p.val.1 = 1; right; right; right)
    all_goals try (guard_hyp hy : b p.val.2 = 0 ∧ e p.val.2 = 1; right; right; left)
    all_goals try left
    all_goals
      constructor <;> funext i <;> by_cases h : i = p.val.1
      all_goals try solve | simp [two,rail,h,hx,hy,hxy]
      all_goals by_cases k : i = p.val.2
      all_goals try solve | simp [two,rail,k,hx,hy,hxy.symm]
      all_goals simp [two,rail,h,k,ho i h k]
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    refine ⟨?_,?_,fun i hi hj => ?_⟩ <;> simp_all [rail,two,hxy.symm]

lemma two_column (p : Pair m) (b e : Word m) :
    (damping.power m).V (b,e) (two p) =
      (if b = two p ∧ e = 0 then 1/2 else 0) +
      (if b = 0 ∧ e = two p then 1/2 else 0) +
      ((if b = rail p.val.1 ∧ e = rail p.val.2 then 1/2 else 0) +
       (if b = rail p.val.2 ∧ e = rail p.val.1 then 1/2 else 0)) := by
  rw [pair_entry,pair_shape]
  have hx : rail p.val.1 ≠ rail p.val.2 := (rail_inj m).ne p.property.ne
  have hz := two_ne_zero p
  have hi := rail_ne p.val.1
  have hj := rail_ne p.val.2
  split_ifs <;> grind


open Lean in
run_cmd do
  for n in #[``ValidPair, ``pair_entry, ``pair_shape, ``two_column] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
