module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Forest
public import Mathlib.Data.Fintype.Sum

/-! Counting representatives under the combined reversal of delay,
Doppler and pair orientation. Per-sequence rotations enforce distinctness. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Finset AddChar Real
open scoped ComplexConjugate
variable {K N Z : ℕ} [NeZero N]

theorem symmetry (x y : Fin N → ℂ) (t : ℤ) (v : ZMod N) :
    ‖row x y t v‖ = ‖row y x (-t) (-v)‖ := by
  let e := finCongr (by simp : N - t.natAbs = N - (-t).natAbs)
  let a := ((t.toNat : ZMod N) - (-t).toNat)*v
  have he : row x y t v = conj (row y x (-t) (-v)) * ZMod.stdAddChar a := by
    unfold row sample
    rw [map_sum, sum_mul]
    refine Fintype.sum_equiv e _ _ fun i => ?_
    have hl : left (N := N) (-t) (e i) = right (N := N) t i := by
      apply Fin.ext
      simp [left,right,e]
    have hr : right (N := N) (-t) (e i) = left (N := N) t i := rfl
    have hn (j : Fin N) : ZMod.finEquiv N j = (j.val : ZMod N) := by
      cases N with
      | zero => exact Fin.elim0 j
      | succ n => exact (ZMod.natCast_zmod_val (ZMod.finEquiv (n+1) j)).symm
    have ha : -(ZMod.finEquiv N (left (N := N) t i)*v) =
        -(ZMod.finEquiv N (right (N := N) t i)*v) + a := by
      simp only [hn, left, right, Nat.cast_add, a]
      ring
    simp only [hl,hr,mul_neg,neg_neg,map_mul,starRingEnd_self_apply,
      ← AddChar.map_neg_eq_conj,ha,map_add_eq_mul]
    ring
  rw [he]
  simp [ZMod.stdAddChar_apply]

abbrev Trial (K Z : ℕ) :=
  (Fin K × Fin (Z-1)) ⊕ ({ij : Fin K × Fin K // ij.1 < ij.2} × Fin (2*Z-1))

def unpack : Trial K Z → Fin K × Fin K × ℤ
  | .inl (i,t) => (i,i,t.val+1)
  | .inr (ij,t) => (ij.val.1,ij.val.2,(t.val : ℤ) + 1 - Z)

theorem oriented (w : Trial K Z) :
    (unpack w).1 ≠ (unpack w).2.1 ∨ 0 < (unpack w).2.2 := by
  rcases w with ⟨i,t⟩|⟨ij,t⟩
  · right; simp [unpack]
  · exact Or.inl (ne_of_lt ij.property)

def trials (K N Z : ℕ) := N * (K * (Z-1) + K.choose 2 * (2*Z-1))

theorem trials_count (K N Z : ℕ) [NeZero N] :
    Fintype.card (ZMod N × Trial K Z) = trials K N Z := by
  simp only [Trial, Fintype.card_prod, Fintype.card_sum, ZMod.card,
    Fintype.card_fin, Fintype.card_subtype, Fintype.card_product_filter_lt, trials]

theorem representative (i j : Fin K) (t : ℤ) (ht : t.natAbs < Z)
    (hne : ¬(i = j ∧ t = 0)) :
    ∃ w : Trial K Z, unpack w = (i,j,t) ∨ unpack w = (j,i,-t) := by
  have hc (a b : Fin K) (hab : a < b) (s : ℤ) (hs : s.natAbs < Z) :
      ∃ w : Trial K Z, unpack w = (a,b,s) := by
    refine ⟨.inr (⟨(a,b),hab⟩,⟨(s+Z-1).toNat,by omega⟩),?_⟩
    simp only [unpack, Prod.mk.injEq, true_and]
    omega
  rcases lt_trichotomy i j with h|rfl|h
  · obtain ⟨w,hw⟩ := hc i j h t ht
    exact ⟨w,Or.inl hw⟩
  · have h : t ≠ 0 := fun h => hne ⟨rfl,h⟩
    refine ⟨.inl (i,⟨t.natAbs-1, by omega⟩),?_⟩
    simp only [unpack, Prod.mk.injEq, true_and]
    omega
  · obtain ⟨w,hw⟩ := hc j i h (-t) (by omega)
    exact ⟨w,Or.inr hw⟩

theorem from_trials {B : ℝ} (hb : 0 ≤ B) (s : Fin K → Fin N → ℂ)
    (hu : ∀ i n, ‖s i n‖ = 1)
    (hs : ∀ (v : ZMod N) (w : Trial K Z),
      ‖row (s (unpack w).1) (s (unpack w).2.1) (unpack w).2.2 v‖ ≤ B) :
    ∀ i j t v, Int.natAbs t < Z → ¬(i = j ∧ t = 0 ∧ v = 0) →
      ‖row (s i) (s j) t v‖ ≤ B := by
  intro i j t v ht hn
  by_cases h : i = j ∧ t = 0
  · rcases h with ⟨rfl,rfl⟩
    simp only [true_and] at hn
    simpa [spike (hu _) v,hn] using hb
  obtain ⟨w,hw|hw⟩ := representative i j t ht h
  · simpa [hw] using hs v w
  rw [symmetry]
  simpa [hw] using hs (-v) w

theorem rotate_family [NeZero K] {B : ℝ} (hb : 0 ≤ B) (s : Fin K → Fin N → ℂ)
    (hu : ∀ i n, ‖s i n‖ = 1)
    (hs : ∀ (v : ZMod N) (w : Trial K Z),
      ‖row (s (unpack w).1) (s (unpack w).2.1) (unpack w).2.2 v‖ ≤ B) :
    theta K N Z ≤ B := by
  let a := fun i => ZMod.stdAddChar (ZMod.finEquiv K i) * conj (s i 0)
  have ha (i) : ‖a i‖ = 1 := by simp [a,hu,ZMod.stdAddChar_apply]
  let f := fun i n => a i * s i n
  have hf (i) : f i 0 = ZMod.stdAddChar (ZMod.finEquiv K i) := by
    unfold f a
    rw [mul_assoc, mul_comm (conj _), Complex.mul_conj', hu]
    simp
  have hd : Function.Injective f := by
    intro i j he
    have hh := congrFun he 0
    rw [hf,hf] at hh
    exact (ZMod.finEquiv K).injective (ZMod.injective_stdAddChar hh)
  let F : Family K N := ⟨f,fun i n => by simp [f,ha,hu],hd⟩
  apply ciInf_le_of_le (show BddBelow (Set.range fun G : Family K N => peak G Z)
    from ⟨0, by rintro _ ⟨G,rfl⟩; exact peak_nonneg G _⟩) F
  apply csSup_le ⟨0,Set.mem_insert 0 _⟩
  rintro _ (rfl|⟨i,j,t,v,ht,hn,rfl⟩)
  · exact hb
  have he : row (F.s i) (F.s j) t v = (a i * conj (a j)) * row (s i) (s j) t v := by
    unfold row sample
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by simp only [F,f,map_mul]; ring
  rw [he,norm_mul,norm_mul,Complex.norm_conj,ha,ha,one_mul,one_mul]
  exact from_trials hb s hu hs _ _ _ _ ht hn

abbrev Outcome (K N : ℕ) := PhaseSpace (Fin K × Fin N)

def draw (u : Outcome K N) (i : Fin K) (n : Fin N) := ZMod.stdAddChar (u (i,n))

theorem trial_exp (u : Trial K Z) (v : ZMod N) (a : ℂ) :
    ∑ x : Outcome K N, exp (a * row (draw x (unpack u).1)
        (draw x (unpack u).2.1) (unpack u).2.2 v).re ≤
      Fintype.card (Outcome K N) * exp (N * ‖a‖^2 / 4) := by
  let i := (unpack u).1
  let j := (unpack u).2.1
  let t := (unpack u).2.2
  let l := fun n => (i,left (N := N) t n)
  let r := fun n => (j,right (N := N) t n)
  let c := fun n => a * ZMod.stdAddChar (-(ZMod.finEquiv N (left (N := N) t n)*v))
  have hl : Function.Injective l := by
    intro x y h
    exact Fin.ext (Nat.add_right_cancel (congrArg (fun q => q.2.val) h))
  have hr (x y) (h : x ≤ y) : l x ≠ r y := by
    intro he
    have hij : i = j := congrArg Prod.fst he
    have ht : 0 < t := (oriented u).resolve_left (not_not.mpr hij)
    have hh := congrArg (fun q => q.2.val) he
    simp only [l,r,left,right] at hh
    omega
  have hc (k) : ‖c k‖ = ‖a‖ := by simp [c,ZMod.stdAddChar_apply]
  refine le_trans ?_ (le_trans (forest l r c ‖a‖ hl hr hc univ) ?_)
  · apply le_of_eq
    refine sum_congr rfl fun x _ => ?_
    unfold row sample
    rw [mul_sum]
    congr 2
    exact sum_congr rfl fun k _ => by simp only [draw,term,l,r,c,i,j,t]; ring
  · rw [card_univ,Fintype.card_fin]
    gcongr
    exact Nat.sub_le _ _

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
