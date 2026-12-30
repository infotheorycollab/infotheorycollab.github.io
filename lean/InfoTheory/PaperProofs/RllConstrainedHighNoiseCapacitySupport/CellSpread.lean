import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellSeeds

/-! Conditional Walsh moments for sets with every gap larger than L.
Only a cell start uses the previous seed. For an interior site, the
new independent current seed suffices to make the product mean vanish. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section
variable {T n : ℕ}

def Spread (L : ℕ) (s : Finset (Fin T)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → i.val + L < j.val

def cellCharacter (s : Finset (Fin T)) (x : Words T) := ∏ i ∈ s, spin (x i)

def cellMoment (n : ℕ) (s : Finset (Fin T)) := av (cellLaw n T) (cellCharacter s)

lemma seed_separated (θ : Fin (n+1)) (i j : Fin T) (h : i.val + (n+1) < j.val) :
    (paddedIndex θ i).val < (paddedIndex θ j).val ∧
    ((θ.val+j.val)%(n+1) = 0 →
      (paddedIndex θ i).val+1 < (paddedIndex θ j).val) := by
  have e : θ.val+i.val+(n+1) < θ.val+j.val := by omega
  have hle : (θ.val+i.val+(n+1))/(n+1) ≤ (θ.val+j.val)/(n+1) := Nat.div_le_div_right e.le
  rw [Nat.add_div_right _ (Nat.succ_pos n)] at hle
  refine ⟨hle, ?_⟩
  intro hz
  change (θ.val+i.val)/(n+1)+1 < (θ.val+j.val)/(n+1)
  have hm := Nat.mod_add_div (θ.val+j.val) (n+1)
  rw [hz,zero_add] at hm
  apply (Nat.mul_lt_mul_left (Nat.succ_pos n)).mp
  rw [hm,Nat.mul_add,Nat.mul_one]
  exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_div_le _ _) _) e

lemma cellCharacter_flip (θ : Fin (n+1)) (s : Finset (Fin T)) (k : Fin (T+1))
    (h : ∀ i ∈ s, (paddedIndex θ i).val+1 < k.val) (x : Words (T+1)) :
    cellCharacter s (cellRead θ T (flipSeed k x)) =
      cellCharacter s (cellRead θ T x) := by
  refine prod_congr rfl fun i hi => ?_
  have h1 : (paddedIndex θ i).castSucc ≠ k :=
    fun he => by have hv := congrArg Fin.val he; simp at hv; have := h i hi; omega
  have h2 : (paddedIndex θ i).succ ≠ k :=
    fun he => by have hv := congrArg Fin.val he; simp at hv; have := h i hi; omega
  simp [cellRead,flipSeed,h1,h2]

lemma spread_step (θ : Fin (n+1)) (s : Finset (Fin T)) (j : Fin T)
    (h : ∀ i ∈ s, i.val+(n+1) < j.val) :
    av (iidDist fairSeed (T+1)) (cellCharacter (insert j s) ∘ cellRead θ T) =
      (if (θ.val+j.val)%(n+1) = 0 then 1/2 else 0) *
      av (iidDist fairSeed (T+1)) (cellCharacter s ∘ cellRead θ T) := by
  let f := cellCharacter s ∘ cellRead θ T
  let l := paddedIndex θ j
  let o := (θ.val+j.val)%(n+1)
  have hj : j ∉ s := by intro hj; have := h j hj; omega
  have he : cellCharacter (insert j s) ∘ cellRead θ T =
      fun x => f x * cellZ n o (x l.castSucc) (x l.succ) := by
    funext x
    simp only [f,Function.comp_apply,cellCharacter,prod_insert hj]
    rw [mul_comm]
    rfl
  have hsep (i : Fin T) (hi : i ∈ s) := seed_separated θ i j (h i hi)
  have hcur : ∀ x, f (flipSeed l.succ x) = f x := by
    apply cellCharacter_flip θ s l.succ
    intro i hi
    exact Nat.succ_lt_succ (hsep i hi).1
  rw [he]
  by_cases ho : (θ.val+j.val)%(n+1) = 0
  · apply cellZ_disjoint n o l.castSucc l.succ (by simp [Fin.ext_iff]) f _ hcur
    exact cellCharacter_flip θ s l.castSucc (fun i hi => (hsep i hi).2 ho)
  rw [ite_eq_right ho,zero_mul,← av_const (iidDist fairSeed (T+1)) 0]
  apply fair_flip l.succ
  intro x
  rw [hcur,← mul_add]
  have hl : l.castSucc ≠ l.succ := by simp [Fin.ext_iff]
  simp only [flipSeed,ite_eq_right hl,ite_true,cellZ_right,o,ite_eq_right ho,mul_zero]

theorem spread_conditional (θ : Fin (n+1)) (s : Finset (Fin T)) (hs : Spread (n+1) s) :
    av (iidDist fairSeed (T+1)) (cellCharacter s ∘ cellRead θ T) =
      if ∀ i ∈ s, (θ.val+i.val)%(n+1) = 0 then (1/2:ℝ)^s.card else 0 := by
  induction s using Finset.induction_on_max with
  | empty =>
    have he : cellCharacter (∅ : Finset (Fin T)) ∘ cellRead θ T = fun _ => 1 := by
      funext x
      simp [cellCharacter]
    simp [he,av_const]
  | insert j s hj ih =>
    have h : ∀ i ∈ s, i.val+(n+1) < j.val :=
      fun i hi => hs i (mem_insert_of_mem hi) j (mem_insert_self _ _) (hj i hi)
    have hp : Spread (n+1) s :=
      fun i hi l hl => hs i (mem_insert_of_mem hi) l (mem_insert_of_mem hl)
    have hn : j ∉ s := fun h' => lt_irrefl _ (hj j h')
    rw [spread_step θ s j h,ih hp,card_insert_of_notMem hn]
    by_cases hz : (θ.val+j.val)%(n+1) = 0 <;>
      by_cases ha : ∀ i ∈ s, (θ.val+i.val)%(n+1) = 0 <;>
        simp [hz,ha,pow_succ,mul_comm]

end
run_cmd do
  for result in #[``seed_separated, ``cellCharacter_flip, ``spread_step, ``spread_conditional] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
