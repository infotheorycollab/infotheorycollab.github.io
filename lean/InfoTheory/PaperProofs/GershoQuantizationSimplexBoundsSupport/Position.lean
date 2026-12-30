import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Witness
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Movement

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open Metric MeasureTheory Module Set

variable {ι : Type*} [Fintype ι] {b : PeriodBasis 3}

noncomputable def inPosition (b : PeriodBasis 3) (ι : Type*) :=
  ⋂ n : Fin 4, genericSet b (exclusion n) ι

theorem position_dense (b : PeriodBasis 3) :
    Dense (inPosition b ι) :=
  dense_iInter_of_Gδ (fun n => (generic_dense b (exclusion n)).1)
    (fun n => (generic_dense b (exclusion n)).2)

theorem tuple_test {Y : ι → Source 3} (h : Y ∈ inPosition b ι)
    (n : Fin 4) (i : Fin ((n.val+1)+1) ↪ ι)
    (g : Fin ((n.val+1)+1) → periodGroup b) :
    positionTest (n.val+1) (fun k => Y (i k)+(g k).val) ≠ 0 :=
  mem_iInter.mp (mem_iInter.mp (mem_iInter.mp h n) i) g

theorem position_distinct {Y : ι → Source 3} (h : Y ∈ inPosition b ι)
    {i j : ι} (eq : Y i-Y j ∈ periodGroup b) : i = j := by
  classical
  by_contra hn
  let v : Fin 2 ↪ ι := ⟨![i,j],by
    intro m n
    fin_cases m <;> fin_cases n <;> simp [hn,Ne.symm hn]⟩
  let g : Fin 2 → periodGroup b := ![0,⟨Y i-Y j,eq⟩]
  let p := fun k : Fin 2 => Y (v k) + (g k).val
  have k : positionTest 1 p ≠ 0 := tuple_test h 0 v g
  have e : p 1 = p 0 := by
    change Y j + (Y i - Y j) = Y i + 0
    abel
  apply k
  unfold positionTest
  have z : (liftDiff p).det = 0 := by
    rw [Matrix.det_unique]
    change liftEntry (p 1) 0 - liftEntry (p 0) 0 = 0
    rw [e,sub_self]
  rw [z,zero_mul]

theorem position_sep {Y : ι → Source 3} (h : Y ∈ inPosition b ι) :
    Function.Injective Y ∧ Separated b (range Y) := by
  constructor
  · intro i j e
    exact position_distinct h (by rw [e]; simp)
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hij
    exact congrArg _ (position_distinct h hij)

/-- All possible coincidences up to cutoff involve sites at pairwise distance
at most 7/3, hence below the threshold 3. -/
def LocalPosition (S : Set (Source 3)) : Prop :=
  ∀ n : Fin 4, ∀ p : Fin ((n.val+1)+1) → Source 3, Function.Injective p →
    (∀ i, p i ∈ S) → (∀ i j, dist (p i) (p j) ≤ 3) → positionTest (n.val+1) p ≠ 0

def LongPeriod (b : PeriodBasis 3) : Prop :=
  ∀ x y, dist x y ≤ 3 → x-y ∈ periodGroup b → x = y

theorem position_lift (hb : LongPeriod b) {Y : ι → Source 3} (h : Y ∈ inPosition b ι) :
    LocalPosition (sites b (range Y)) := by
  intro n p hi hp hd
  have rep (k : Fin ((n.val+1)+1)) : ∃ i, p k-Y i ∈ periodGroup b := by
    obtain ⟨_,⟨i,rfl⟩,hki⟩ := hp k
    exact ⟨i,hki⟩
  choose f hf using rep
  have inj : Function.Injective f := by
    intro i j e
    apply hi
    apply hb _ _ (hd i j)
    have hh := (periodGroup b).sub_mem (hf i) (hf j)
    rwa [e,sub_sub_sub_cancel_right] at hh
  let g := fun k => (⟨p k-Y (f k),hf k⟩ : periodGroup b)
  have hn := tuple_test h n ⟨f,inj⟩ g
  have eq : (fun k => Y (f k)+(g k).val) = p := by funext i; unfold g; simp
  exact eq ▸ (show positionTest (n.val+1) (fun k => Y (f k)+(g k).val) ≠ 0 from hn)

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
