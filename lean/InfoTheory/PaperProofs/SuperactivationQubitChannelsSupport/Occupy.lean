import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.PathCuts
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

variable {n m : ℕ} (a : Fin m → Fin n)

def occupied (s : Cut m) : Word n := fun r => if ∃ i, a i = r ∧ s i = true then 1 else 0

def onSites := occupied a (fun _ => true)

lemma occupied_one (s : Cut m) (r : Fin n) :
    occupied a s r = 1 ↔ ∃ i, a i = r ∧ s i = true := by
  rw [occupied]; split <;> simp_all

lemma occupied_at (h : Function.Injective a) (s : Cut m) (i : Fin m) :
    occupied a s (a i) = if s i then 1 else 0 := by simp [occupied,h.eq_iff]

lemma occupied_off {r : Fin n} (h : r ∉ Set.range a) (s : Cut m) : occupied a s r = 0 := by
  rw [occupied,if_neg]
  rintro ⟨i,e,_⟩
  exact h ⟨i,e⟩

lemma occupied_inj (h : Function.Injective a) : Function.Injective (occupied a) := by
  intro s t e
  funext i
  have he := congrFun e (a i)
  rw [occupied_at a h,occupied_at a h] at he
  cases hs : s i <;> cases ht : t i <;> simp_all

lemma occupied_eq {c : Fin m → Fin n} {s t : Cut m}
    (h : ∀ i j, a i = c j → i = j) :
    occupied a s = occupied c t ↔ s = t ∧ ∀ i, s i = true → a i = c i := by
  have sub {a c : Fin m → Fin n} {s t : Cut m} (he : occupied a s = occupied c t)
      (hp : ∀ i j, a i = c j → i = j) (i : Fin m) (hi : s i = true) :
      t i = true ∧ a i = c i := by
    have hz : occupied c t (a i) = 1 := he ▸ (occupied_one _ _ _).mpr ⟨i,rfl,hi⟩
    obtain ⟨j,hj,hk⟩ := (occupied_one _ _ _).mp hz
    obtain rfl := hp i j hj.symm
    exact ⟨hk,hj.symm⟩
  constructor
  · intro he
    refine ⟨funext fun i => ?_, fun i hi => (sub he h i hi).2⟩
    exact Bool.eq_iff_iff.mpr ⟨fun r => (sub he h i r).1,
      fun r => (sub he.symm (fun x y z => (h y x z.symm).symm) i r).1⟩
  rintro ⟨rfl,hk⟩
  funext r
  have he : (∃ i, a i = r ∧ s i = true) ↔ ∃ i, c i = r ∧ s i = true :=
    exists_congr fun i => by cases hs : s i <;> simp [*,hk]
  simp only [occupied,he]

lemma occupied_amplitude (h : Function.Injective a) (s : Cut m) :
    (damping.power n).V (occupied a s,occupied a (revCut s)) (onSites a) = halfAmp ^ m := by
  let f := fun r => halfEntry (occupied a s r) (occupied a (revCut s) r) (onSites a r)
  change ∏ r, f r = _
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image a)),Finset.prod_image h.injOn]
  · have he (i : Fin m) : f (a i) = halfAmp := by
      simp only [f,onSites,occupied_at a h,revCut]
      by_cases hs : s i = true <;> simp [halfEntry,hs]
    simp [he]
  intro r _ hr
  have hn : r ∉ Set.range a := fun ⟨i,e⟩ => hr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e⟩)
  simp [f,onSites,occupied_off a hn,halfEntry]

lemma occupied_support (h : Function.Injective a) (b e : Word n)
    (hn : (damping.power n).V (b,e) (onSites a) ≠ 0) :
    ∃ s : Cut m, occupied a s = b ∧ occupied a (revCut s) = e := by
  let s : Cut m := fun i => decide (b (a i) = 1)
  have hs (r : Fin n) : occupied a s r = b r ∧ occupied a (revCut s) r = e r := by
    have ne : halfEntry (b r) (e r) (onSites a r) ≠ 0 :=
      fun hz => hn (Finset.prod_eq_zero (Finset.mem_univ r) hz)
    by_cases hr : r ∈ Set.range a
    · obtain ⟨i,rfl⟩ := hr
      simp only [onSites,occupied_at a h,revCut,s] at ne ⊢
      have hb : b (a i) = 0 ∨ b (a i) = 1 := (by decide : ∀ t : Bit, t = 0 ∨ t = 1) _
      have he : e (a i) = 0 ∨ e (a i) = 1 := (by decide : ∀ t : Bit, t = 0 ∨ t = 1) _
      rcases hb with hb|hb <;> rcases he with he|he <;> simp [halfEntry,hb,he] at ne ⊢
    simp [onSites,occupied_off a hr,halfEntry] at ne ⊢
    grind
  exact ⟨s,funext fun r => (hs r).1,funext fun r => (hs r).2⟩


open Lean in
run_cmd do
  for n in #[``occupied, ``onSites, ``occupied_one, ``occupied_at, ``occupied_off, ``occupied_inj, ``occupied_eq, ``occupied_amplitude, ``occupied_support] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
