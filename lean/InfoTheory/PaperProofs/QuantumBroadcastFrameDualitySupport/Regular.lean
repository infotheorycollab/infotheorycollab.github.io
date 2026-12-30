import Mathlib.Analysis.Subadditive
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Local

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Real
open scoped Classical

namespace CQ
open Filter
open scoped Topology
variable {L X Y : Type} {d : ℕ} [Fintype L] [Fintype Y]
variable (N : Channel X Y d)

def score (p : ProbDist L) (xs : List (Input L X)) :=
  S p (block (first N) xs) - S p (block (second N) xs)

def scores (n : ℕ) : Set ℝ := {v | ∃ (A : Type) (inst : Fintype A)
  (p : ProbDist A) (xs : List (Input A X)), xs.length = n ∧ score N p xs = v}

def Γ (n : ℕ) := sSup (scores N n)
def normalized := (fun n : ℕ => Γ N n / n) '' Ici 1
def regularized := sSup (normalized N)

def productLaw {X : Type} : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] (p : ProbDist A) (r : ProbDist B)
    (f : Input A X → Wire A) (g : Input B X → Wire B) (k : Input (A × B) X → Wire (A × B))
    (xs : List (Input A X)) (ys : List (Input B X)),
    (∀ x, k (x ∘ Prod.fst) = (f x).pull Prod.fst) →
    (∀ y, k (y ∘ Prod.snd) = (g y).pull Prod.snd) →
    S (p.prod r) (block k ((xs.map fun x => x ∘ Prod.fst) ++ (ys.map fun y => y ∘ Prod.snd))) =
      S p (block f xs) + S r (block g ys)

lemma product_score (h : productLaw (X:=X)) {m n : ℕ} {a b : ℝ}
    (ha : a ∈ scores N m) (hb : b ∈ scores N n) : a+b ∈ scores N (m+n) := by
  obtain ⟨A,instA,p,xs,rfl,rfl⟩ := ha
  obtain ⟨B,instB,r,ys,rfl,rfl⟩ := hb
  refine ⟨A × B,_,p.prod r,(xs.map fun x => x ∘ Prod.fst) ++
    (ys.map fun y => y ∘ Prod.snd),by simp,?_⟩
  unfold score
  rw [h A B p r (first N) (first N) (first N) xs ys (fun _ => rfl) (fun _ => rfl),
      h A B p r (second N) (second N) (second N) xs ys (fun _ => rfl) (fun _ => rfl)]
  ring

variable [nx : Nonempty X]
include nx

lemma scores_ne (n : ℕ) : (scores N n).Nonempty := by
  let xs : List (Input Unit X) := List.replicate n (fun _ => Classical.arbitrary X)
  exact ⟨_,Unit,_,ProbDist.uniform,xs,by simp [xs],rfl⟩

structure RegularInputs (N : Channel X Y d) : Prop where
  entropy : ∀ (A : Type) [Fintype A] (p : ProbDist A), EntropyLaws p
  product : productLaw (X:=X)
  finite : BddAbove (gaps N)

lemma score_le (h : RegularInputs N) {n : ℕ} {v : ℝ} (hv : v ∈ scores N n) :
    v ≤ n * sSup (gaps N) := by
  obtain ⟨A,inst,p,xs,rfl,rfl⟩ := hv
  exact block_bound N p (h.entropy A p) (fun _ hm => le_csSup h.finite hm) xs

lemma bounded (h : RegularInputs N) (n : ℕ) : BddAbove (scores N n) :=
  ⟨_,fun _ hv => score_le N h hv⟩

lemma normalized_le (h : RegularInputs N) {n : ℕ} (hn : 0 < n) :
    Γ N n / n ≤ sSup (gaps N) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn),mul_comm]
  exact csSup_le (scores_ne N n) fun _ hv => score_le N h hv

lemma superadditive (h : RegularInputs N) (m n : ℕ) :
    Γ N m + Γ N n ≤ Γ N (m+n) := by
  rw [← le_sub_iff_add_le]
  apply csSup_le (scores_ne N m)
  intro a ha
  rw [le_sub_iff_add_le,← le_sub_iff_add_le']
  exact csSup_le (scores_ne N n) fun b hb =>
    le_sub_iff_add_le'.mpr (le_csSup (bounded N h _) (product_score N h.product ha hb))

lemma normalized_ne : (normalized N).Nonempty :=
  ⟨_,1,show (1:ℕ) ∈ Ici 1 from Set.mem_Ici.mpr le_rfl,rfl⟩

lemma normalized_bdd (h : RegularInputs N) : BddAbove (normalized N) := by
  refine ⟨sSup (gaps N),?_⟩
  rintro _ ⟨n,hn,rfl⟩
  exact normalized_le N h hn

theorem limit_chain (h : RegularInputs N) :
    Γ N 1 ≤ regularized N ∧ regularized N ≤ sSup (gaps N) ∧
    Tendsto (fun n : ℕ => Γ N n / n) atTop (𝓝 (regularized N)) := by
  have ht : sSup (gaps N) ∈ upperBounds (normalized N) := by
    rintro _ ⟨n,hn,rfl⟩
    exact normalized_le N h hn
  refine ⟨le_csSup (normalized_bdd N h) ⟨1,show (1:ℕ) ∈ Ici 1 from Set.mem_Ici.mpr le_rfl,by simp⟩,
    csSup_le (normalized_ne N) ht,?_⟩
  have hs : Subadditive (fun n => -Γ N n) := by
    intro m n
    simpa only [neg_add] using neg_le_neg (superadditive N h m n)
  have hb : BddBelow (range fun n : ℕ => -Γ N n / n) := by
    refine ⟨min 0 (-sSup (gaps N)),?_⟩
    rintro _ ⟨n,rfl⟩
    rcases n with _|n
    · simp
    dsimp only
    rw [neg_div]
    exact (min_le_right _ _).trans (neg_le_neg (normalized_le N h (Nat.succ_pos n)))
  have hl := (hs.tendsto_lim hb).neg
  simp only [neg_div,neg_neg] at hl
  have he : -hs.lim = regularized N := by
    apply le_antisymm
    · apply le_of_tendsto hl
      filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
      exact le_csSup (normalized_bdd N h) ⟨n,hn,rfl⟩
    apply csSup_le (normalized_ne N)
    rintro _ ⟨n,hn,rfl⟩
    have hn' : n ≠ 0 := Nat.ne_of_gt hn
    simpa only [neg_div,neg_neg] using neg_le_neg (hs.lim_le_div hb hn')
  rwa [he] at hl

end CQ

open Lean in
run_cmd do
  for n in #[``CQ.limit_chain] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
