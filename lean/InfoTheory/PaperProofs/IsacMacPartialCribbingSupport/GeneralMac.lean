import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Reset
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical

/-- A general discrete memoryless two-user ISAC MAC with finite nonempty alphabets,
receiver CSI, strictly causal echoes, and bounded per-symbol distortions. -/
structure GeneralChannel where
  S : Type
  X₁ : Type
  X₂ : Type
  Y : Type
  Z₁ : Type
  Z₂ : Type
  S₁ : Type
  S₂ : Type
  [fS : Fintype S]
  [fX₁ : Fintype X₁]
  [fX₂ : Fintype X₂]
  [fY : Fintype Y]
  [fZ₁ : Fintype Z₁]
  [fZ₂ : Fintype Z₂]
  [fS₁ : Fintype S₁]
  [fS₂ : Fintype S₂]
  [nS : Nonempty S]
  [nX₁ : Nonempty X₁]
  [nX₂ : Nonempty X₂]
  [nY : Nonempty Y]
  [nZ₁ : Nonempty Z₁]
  [nZ₂ : Nonempty Z₂]
  [nS₁ : Nonempty S₁]
  [nS₂ : Nonempty S₂]
  pS : ProbDist S
  W : X₁ × X₂ × S → ProbDist (Y × Z₁ × Z₂)
  d₁ : S → S₁ → ℝ
  d₂ : S → S₂ → ℝ
  dmax : ℝ
  hd₁ : ∀ s a, d₁ s a ∈ Set.Icc 0 dmax
  hd₂ : ∀ s b, d₂ s b ∈ Set.Icc 0 dmax

namespace GeneralChannel
attribute [instance] fS fX₁ fX₂ fY fZ₁ fZ₂ fS₁ fS₂ nS nX₁ nX₂ nY nZ₁ nZ₂ nS₁ nS₂

/-- A deterministic k-use causal strategy tree: at use i, the input depends on the
previous i echoes. -/
abbrev Strat (Z X : Type) (k : ℕ) := (i : Fin k) → (Fin i.1 → Z) → X

/-- Full k-use trajectory (S^k, Y^k, Z_1^k, Z_2^k). -/
abbrev Traj (C : GeneralChannel) (k : ℕ) :=
  (Fin k → C.S) × (Fin k → C.Y) × (Fin k → C.Z₁) × (Fin k → C.Z₂)

def stepPmf (C : GeneralChannel) {k : ℕ}
    (k₁ : Strat C.Z₁ C.X₁ k) (k₂ : Strat C.Z₂ C.X₂ k)
    (t : Traj C k) (i : Fin k) : ℝ :=
  C.pS.pmf (t.1 i) *
    (C.W (k₁ i (fun j => t.2.2.1 ⟨j.1, j.2.trans i.2⟩),
          k₂ i (fun j => t.2.2.2 ⟨j.1, j.2.trans i.2⟩),
          t.1 i)).pmf (t.2.1 i, t.2.2.1 i, t.2.2.2 i)

def finSnoc {α : Type} {k : ℕ} (f : Fin k → α) (a : α) : Fin (k + 1) → α :=
  fun i => if h : i.1 < k then f ⟨i.1, h⟩ else a

theorem finSnoc_castSucc {α : Type} {k : ℕ} (f : Fin k → α) (a : α) (i : Fin k) :
    finSnoc f a i.castSucc = f i := by
  simp [finSnoc, i.2]

theorem finSnoc_last {α : Type} {k : ℕ} (f : Fin k → α) (a : α) :
    finSnoc f a (Fin.last k) = a := by
  simp [finSnoc]

def trajSnocEquiv (C : GeneralChannel) (k : ℕ) :
    Traj C (k + 1) ≃ Traj C k × (C.S × C.Y × C.Z₁ × C.Z₂) where
  toFun t :=
    ((fun i => t.1 i.castSucc, fun i => t.2.1 i.castSucc,
      fun i => t.2.2.1 i.castSucc, fun i => t.2.2.2 i.castSucc),
     (t.1 (Fin.last k), t.2.1 (Fin.last k), t.2.2.1 (Fin.last k), t.2.2.2 (Fin.last k)))
  invFun p :=
    (finSnoc p.1.1 p.2.1, finSnoc p.1.2.1 p.2.2.1,
     finSnoc p.1.2.2.1 p.2.2.2.1, finSnoc p.1.2.2.2 p.2.2.2.2)
  left_inv t := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    · funext i; refine Fin.lastCases ?_ ?_ i <;> simp [finSnoc_last, finSnoc_castSucc]
  right_inv p := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
      (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
    first | (funext i; simp [finSnoc_castSucc]) | simp [finSnoc_last]

private theorem strat_congr {Z X : Type} {n : ℕ} (k : Strat Z X n) {a b : Fin n} (hab : a = b)
    (f : Fin a.1 → Z) (g : Fin b.1 → Z)
    (hfg : ∀ r (hr1 : r < a.1) (hr2 : r < b.1), f ⟨r, hr1⟩ = g ⟨r, hr2⟩) :
    k a f = k b g := by
  subst hab
  congr 1
  funext r
  exact hfg r.1 r.2 r.2

theorem stepPmf_nonneg (C : GeneralChannel) {k : ℕ}
    (k₁ : Strat C.Z₁ C.X₁ k) (k₂ : Strat C.Z₂ C.X₂ k) (t : Traj C k) (i : Fin k) :
    0 ≤ C.stepPmf k₁ k₂ t i :=
  mul_nonneg (C.pS.nonneg _) ((C.W _).nonneg _)

theorem trajPmf_sum_one (C : GeneralChannel) :
    ∀ (k : ℕ) (k₁ : Strat C.Z₁ C.X₁ k) (k₂ : Strat C.Z₂ C.X₂ k),
      ∑ t : Traj C k, ∏ i : Fin k, C.stepPmf k₁ k₂ t i = 1
  | 0, _, _ => by
      letI : Unique (Traj C 0) :=
        ⟨⟨(Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0)⟩, fun t => by
          refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
          · funext i; exact Fin.elim0 i⟩
      simp
  | k + 1, k₁, k₂ => by
      let e := C.trajSnocEquiv k
      rw [Fintype.sum_equiv e _ (fun p => ∏ i : Fin (k + 1), C.stepPmf k₁ k₂ (e.symm p) i)
        (fun t => by simp [e])]
      rw [Fintype.sum_prod_type]
      let k₁' : Strat C.Z₁ C.X₁ k := fun i z => k₁ i.castSucc z
      let k₂' : Strat C.Z₂ C.X₂ k := fun i z => k₂ i.castSucc z
      have hsplit : ∀ (p : Traj C k) (q : C.S × C.Y × C.Z₁ × C.Z₂),
          (∏ i : Fin (k + 1), C.stepPmf k₁ k₂ (e.symm (p, q)) i) =
          (∏ i : Fin k, C.stepPmf k₁' k₂' p i) *
          (C.pS.pmf q.1 * (C.W (k₁ (Fin.last k) p.2.2.1, k₂ (Fin.last k) p.2.2.2, q.1)).pmf q.2) := by
        intro p q
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine prod_congr rfl fun i _ => ?_
          have h1 : (fun j : Fin i.1 => finSnoc p.2.2.1 q.2.2.1 ⟨j.1, j.2.trans i.castSucc.2⟩) =
              (fun j : Fin i.1 => p.2.2.1 ⟨j.1, j.2.trans i.2⟩) := by
            funext j; simp [finSnoc, j.2.trans i.2]
          have h2 : (fun j : Fin i.1 => finSnoc p.2.2.2 q.2.2.2 ⟨j.1, j.2.trans i.castSucc.2⟩) =
              (fun j : Fin i.1 => p.2.2.2 ⟨j.1, j.2.trans i.2⟩) := by
            funext j; simp [finSnoc, j.2.trans i.2]
          simp only [stepPmf, e, trajSnocEquiv, Equiv.coe_fn_symm_mk, finSnoc_castSucc, k₁', k₂']
          congr 3
          refine Prod.ext ?_ (Prod.ext ?_ rfl)
          · exact strat_congr k₁ rfl _ _ fun r hr _ => by
              have hlt : r < k := hr.trans i.2
              simp [finSnoc, hlt]
          · exact strat_congr k₂ rfl _ _ fun r hr _ => by
              have hlt : r < k := hr.trans i.2
              simp [finSnoc, hlt]
        · have h1 : (fun j : Fin (Fin.last k).1 => finSnoc p.2.2.1 q.2.2.1 ⟨j.1, j.2.trans (Fin.last k).2⟩) =
              p.2.2.1 := by
            funext j; simp [finSnoc]
          have h2 : (fun j : Fin (Fin.last k).1 => finSnoc p.2.2.2 q.2.2.2 ⟨j.1, j.2.trans (Fin.last k).2⟩) =
              p.2.2.2 := by
            funext j; simp [finSnoc]
          simp only [stepPmf, e, trajSnocEquiv, Equiv.coe_fn_symm_mk, finSnoc_last, h1, h2]
      simp_rw [hsplit, ← mul_sum]
      have hinner : ∀ p : Traj C k,
          ∑ q : C.S × C.Y × C.Z₁ × C.Z₂,
            C.pS.pmf q.1 * (C.W (k₁ (Fin.last k) p.2.2.1, k₂ (Fin.last k) p.2.2.2, q.1)).pmf q.2 = 1 := by
        intro p
        rw [Fintype.sum_prod_type]
        simp_rw [← mul_sum, ProbDist.sum_one, mul_one]
        exact C.pS.sum_one
      simp_rw [hinner, mul_one]
      exact trajPmf_sum_one C k k₁' k₂'

/-- Joint distribution of (S^k, Y^k, Z_1^k, Z_2^k) induced by strategies (k₁, k₂). -/
def trajDist (C : GeneralChannel) {k : ℕ}
    (k₁ : Strat C.Z₁ C.X₁ k) (k₂ : Strat C.Z₂ C.X₂ k) : ProbDist (Traj C k) where
  pmf t := ∏ i : Fin k, C.stepPmf k₁ k₂ t i
  nonneg t := prod_nonneg fun i _ => C.stepPmf_nonneg k₁ k₂ t i
  sum_one := C.trajPmf_sum_one k k₁ k₂

/-- The k-use causal-strategy superchannel W^(k) as a Strategy.Experiment. -/
def experiment (C : GeneralChannel) (k : ℕ) : Strategy.Experiment where
  K := Strat C.Z₁ C.X₁ k
  L := Strat C.Z₂ C.X₂ k
  Y := (Fin k → C.Y) × (Fin k → C.S)
  A := (Fin k → C.Z₁) → (Fin k → C.S₁)
  B := (Fin k → C.Z₂) → (Fin k → C.S₂)
  W p := (C.trajDist p.1 p.2).map (fun t => (t.2.1, t.1))
  left k₁ k₂ a :=
    ∑ t : Traj C k, (C.trajDist k₁ k₂).pmf t *
      ((∑ i : Fin k, C.d₁ (t.1 i) (a t.2.2.1 i)) / (k : ℝ))
  right k₂ k₁ b :=
    ∑ t : Traj C k, (C.trajDist k₁ k₂).pmf t *
      ((∑ i : Fin k, C.d₂ (t.1 i) (b t.2.2.2 i)) / (k : ℝ))

theorem nonempty_experiment (C : GeneralChannel) (k : ℕ) :
    Nonempty (C.experiment k).K ∧ Nonempty (C.experiment k).L :=
  ⟨⟨fun _ _ => Classical.arbitrary C.X₁⟩, ⟨fun _ _ => Classical.arbitrary C.X₂⟩⟩

def costBound (C : GeneralChannel) : ℝ := max 1 C.dmax

theorem limited_experiment (C : GeneralChannel) {k : ℕ} (hk : 0 < k) :
    Strategy.limited (C.experiment k) C.costBound := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdmax : C.dmax ≤ C.costBound := le_max_right 1 C.dmax
  refine ⟨le_max_left 1 C.dmax, fun k₁ k₂ a => ?_, fun k₂ k₁ b => ?_⟩
  · constructor
    · refine sum_nonneg fun t _ => mul_nonneg ((C.trajDist k₁ k₂).nonneg t) ?_
      exact div_nonneg (sum_nonneg fun i _ => (C.hd₁ _ _).1) hkR.le
    · calc
        _ ≤ ∑ t : Traj C k, (C.trajDist k₁ k₂).pmf t * C.costBound := by
          refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ ((C.trajDist k₁ k₂).nonneg t)
          rw [div_le_iff₀ hkR]
          calc
            ∑ i : Fin k, C.d₁ (t.1 i) (a t.2.2.1 i)
              ≤ ∑ _i : Fin k, C.costBound := sum_le_sum fun i _ => (C.hd₁ _ _).2.trans hdmax
            _ = C.costBound * (k : ℝ) := by simp [mul_comm]
        _ = C.costBound := by rw [← sum_mul, ProbDist.sum_one, one_mul]
  · constructor
    · refine sum_nonneg fun t _ => mul_nonneg ((C.trajDist k₁ k₂).nonneg t) ?_
      exact div_nonneg (sum_nonneg fun i _ => (C.hd₂ _ _).1) hkR.le
    · calc
        _ ≤ ∑ t : Traj C k, (C.trajDist k₁ k₂).pmf t * C.costBound := by
          refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ ((C.trajDist k₁ k₂).nonneg t)
          rw [div_le_iff₀ hkR]
          calc
            ∑ i : Fin k, C.d₂ (t.1 i) (b t.2.2.2 i)
              ≤ ∑ _i : Fin k, C.costBound := sum_le_sum fun i _ => (C.hd₂ _ _).2.trans hdmax
            _ = C.costBound * (k : ℝ) := by simp [mul_comm]
        _ = C.costBound := by rw [← sum_mul, ProbDist.sum_one, one_mul]

/-- Concatenate two strategies, resetting the echo history at boundary m. -/
def concatStrat {Z X : Type} {m n : ℕ} (k₁ : Strat Z X m) (k₂ : Strat Z X n) :
    Strat Z X (m + n) :=
  fun i z =>
    if h : i.1 < m then
      k₁ ⟨i.1, h⟩ (fun j => z ⟨j.1, j.2⟩)
    else
      k₂ ⟨i.1 - m, by omega⟩ (fun j => z ⟨m + j.1, by have hj : j.1 < i.1 - m := j.2; omega⟩)

def finAppend {α : Type} {m n : ℕ} (f : Fin m → α) (g : Fin n → α) : Fin (m + n) → α :=
  fun i => if h : i.1 < m then f ⟨i.1, h⟩ else g ⟨i.1 - m, by omega⟩

theorem finAppend_castAdd {α : Type} {m n : ℕ} (f : Fin m → α) (g : Fin n → α) (i : Fin m) :
    finAppend f g (Fin.castAdd n i) = f i := by
  simp [finAppend, i.2]

theorem finAppend_natAdd {α : Type} {m n : ℕ} (f : Fin m → α) (g : Fin n → α) (j : Fin n) :
    finAppend f g (Fin.natAdd m j) = g j := by
  have h : ¬ (m + j.1 < m) := by omega
  simp [finAppend, h]

def trajAppend (C : GeneralChannel) {m n : ℕ} (p : Traj C m × Traj C n) : Traj C (m + n) :=
  (finAppend p.1.1 p.2.1, finAppend p.1.2.1 p.2.2.1,
   finAppend p.1.2.2.1 p.2.2.2.1, finAppend p.1.2.2.2 p.2.2.2.2)

def trajAppendEquiv (C : GeneralChannel) (m n : ℕ) :
    Traj C m × Traj C n ≃ Traj C (m + n) where
  toFun := C.trajAppend
  invFun t :=
    ((fun i => t.1 (Fin.castAdd n i), fun i => t.2.1 (Fin.castAdd n i),
      fun i => t.2.2.1 (Fin.castAdd n i), fun i => t.2.2.2 (Fin.castAdd n i)),
     (fun j => t.1 (Fin.natAdd m j), fun j => t.2.1 (Fin.natAdd m j),
      fun j => t.2.2.1 (Fin.natAdd m j), fun j => t.2.2.2 (Fin.natAdd m j)))
  left_inv p := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
      (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
    · funext i; simp [trajAppend, finAppend_castAdd, finAppend_natAdd]
  right_inv t := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    · funext i
      by_cases h : i.1 < m
      · simp [trajAppend, finAppend, h]
      · have h' : m + (i.1 - m) = i.1 := by omega
        simp [trajAppend, finAppend, h, Fin.natAdd, h']

theorem trajDist_concat (C : GeneralChannel) {m n : ℕ}
    (k₁ : Strat C.Z₁ C.X₁ m) (k₁' : Strat C.Z₁ C.X₁ n)
    (k₂ : Strat C.Z₂ C.X₂ m) (k₂' : Strat C.Z₂ C.X₂ n) :
    C.trajDist (concatStrat k₁ k₁') (concatStrat k₂ k₂') =
    ((C.trajDist k₁ k₂).prod (C.trajDist k₁' k₂')).map C.trajAppend := by
  apply Known.Operational.probDist_eq_of_pmf
  intro t
  have heq : C.trajAppend ((C.trajAppendEquiv m n).symm t) = t :=
    (C.trajAppendEquiv m n).apply_symm_apply t
  let p := (C.trajAppendEquiv m n).symm t
  have hmap : (((C.trajDist k₁ k₂).prod (C.trajDist k₁' k₂')).map C.trajAppend).pmf t =
      ((C.trajDist k₁ k₂).prod (C.trajDist k₁' k₂')).pmf p := by
    simp only [ProbDist.map]
    rw [Finset.sum_eq_single p]
    · simp only [p, heq, ↓reduceIte]
    · intro q _ hqp
      have hne : C.trajAppend q ≠ t := by
        intro hqt
        apply hqp
        exact (C.trajAppendEquiv m n).injective (hqt.trans heq.symm)
      simp [hne]
    · intro h; exact absurd (mem_univ p) h
  rw [hmap]
  have hp : t = C.trajAppend p := heq.symm
  rw [hp]
  simp only [trajDist, ProbDist.prod]
  rw [Fin.prod_univ_add]
  congr 1
  · refine prod_congr rfl fun i _ => ?_
    have hi : (Fin.castAdd n i).1 < m := i.2
    simp only [stepPmf, trajAppend, concatStrat, hi, ↓reduceDIte, finAppend_castAdd]
    congr 3
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · exact strat_congr k₁ (by ext; simp) _ _ fun r hr _ => by
        have hlt : r < m := hr.trans i.2
        simp [finAppend, hlt]
    · exact strat_congr k₂ (by ext; simp) _ _ fun r hr _ => by
        have hlt : r < m := hr.trans i.2
        simp [finAppend, hlt]
  · refine prod_congr rfl fun j _ => ?_
    have hj : ¬ ((Fin.natAdd m j).1 < m) := by simp
    simp only [stepPmf, trajAppend, concatStrat, hj, ↓reduceDIte, finAppend_natAdd]
    congr 3
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · exact strat_congr k₁' (by ext; simp) _ _ fun r _ _ => by
        have hlt : ¬ (m + r < m) := by omega
        simp [finAppend, hlt]
    · exact strat_congr k₂' (by ext; simp) _ _ fun r _ _ => by
        have hlt : ¬ (m + r < m) := by omega
        simp [finAppend, hlt]

def concatEst {Z S' : Type} {m n : ℕ}
    (a : (Fin m → Z) → (Fin m → S')) (b : (Fin n → Z) → (Fin n → S')) :
    (Fin (m + n) → Z) → (Fin (m + n) → S') :=
  fun z => finAppend (a (fun i => z (Fin.castAdd n i))) (b (fun j => z (Fin.natAdd m j)))

theorem probDist_map_comp {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (p : ProbDist α) (f : α → β) (g : β → γ) :
    (p.map f).map g = p.map (g ∘ f) := by
  apply Known.Operational.probDist_eq_of_pmf
  intro c
  simp only [ProbDist.map, Function.comp_apply]
  have h1 : ∀ b : β, (if g b = c then ∑ a : α, if f a = b then p.pmf a else 0 else 0) =
      ∑ a : α, if g b = c ∧ f a = b then p.pmf a else 0 := by
    intro b
    by_cases h : g b = c <;> simp [h]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hne
    simp [Ne.symm hne]
  · intro h; exact absurd (mem_univ (f a)) h

theorem probDist_prod_map_fst {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (p : ProbDist α) (q : ProbDist β) (f : α → γ) :
    (p.prod q).map (f ∘ Prod.fst) = p.map f := by
  apply Known.Operational.probDist_eq_of_pmf
  intro c
  simp only [ProbDist.map, ProbDist.prod, Function.comp_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : f a = c
  · simp [h, ← mul_sum, ProbDist.sum_one]
  · simp [h]

theorem probDist_prod_map_snd {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (p : ProbDist α) (q : ProbDist β) (g : β → γ) :
    (p.prod q).map (g ∘ Prod.snd) = q.map g := by
  apply Known.Operational.probDist_eq_of_pmf
  intro c
  simp only [ProbDist.map, ProbDist.prod, Function.comp_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : g b = c
  · simp [h, ← sum_mul, ProbDist.sum_one]
  · simp [h]

theorem sum_map_eq {α β : Type} [Fintype α] [Fintype β] (p : ProbDist α) (f : α → β) (g : β → ℝ) :
    ∑ b, (p.map f).pmf b * g b = ∑ a, p.pmf a * g (f a) := by
  simp only [ProbDist.map, sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [ite_mul]

/-- Memoryless reset concatenation for the k-use causal-strategy superchannel. -/
def reset_experiment (C : GeneralChannel) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Strategy.Reset (C.experiment m) (C.experiment n) (C.experiment (m + n)) m n where
  k := concatStrat
  l := concatStrat
  a := concatEst
  b := concatEst
  fst y := (fun i => y.1 (Fin.castAdd n i), fun i => y.2 (Fin.castAdd n i))
  snd y := (fun j => y.1 (Fin.natAdd m j), fun j => y.2 (Fin.natAdd m j))
  h₁ i j x y := by
    dsimp only [experiment]
    rw [C.trajDist_concat i j x y, probDist_map_comp]
    apply Known.Operational.probDist_eq_of_pmf
    intro c
    have hcomp := congrArg (fun p : ProbDist ((Fin m → C.Y) × (Fin m → C.S)) => p.pmf c)
      (probDist_map_comp ((C.trajDist i x).prod (C.trajDist j y))
        ((fun t : Traj C (m + n) => (t.2.1, t.1)) ∘ C.trajAppend)
        (fun y : (Fin (m + n) → C.Y) × (Fin (m + n) → C.S) =>
          (fun r => y.1 (Fin.castAdd n r), fun r => y.2 (Fin.castAdd n r))))
    have hc : ((fun y : (Fin (m + n) → C.Y) × (Fin (m + n) → C.S) =>
        (fun r => y.1 (Fin.castAdd n r), fun r => y.2 (Fin.castAdd n r))) ∘
        ((fun t : Traj C (m + n) => (t.2.1, t.1)) ∘ C.trajAppend)) =
        (fun t : Traj C m => (t.2.1, t.1)) ∘ Prod.fst := by
      funext p
      refine Prod.ext ?_ ?_ <;> (funext r; simp [trajAppend, finAppend_castAdd])
    rw [hc, probDist_prod_map_fst] at hcomp
    exact hcomp
  h₂ i j x y := by
    dsimp only [experiment]
    rw [C.trajDist_concat i j x y, probDist_map_comp]
    apply Known.Operational.probDist_eq_of_pmf
    intro c
    have hcomp := congrArg (fun p : ProbDist ((Fin n → C.Y) × (Fin n → C.S)) => p.pmf c)
      (probDist_map_comp ((C.trajDist i x).prod (C.trajDist j y))
        ((fun t : Traj C (m + n) => (t.2.1, t.1)) ∘ C.trajAppend)
        (fun y : (Fin (m + n) → C.Y) × (Fin (m + n) → C.S) =>
          (fun r => y.1 (Fin.natAdd m r), fun r => y.2 (Fin.natAdd m r))))
    have hc : ((fun y : (Fin (m + n) → C.Y) × (Fin (m + n) → C.S) =>
        (fun r => y.1 (Fin.natAdd m r), fun r => y.2 (Fin.natAdd m r))) ∘
        ((fun t : Traj C (m + n) => (t.2.1, t.1)) ∘ C.trajAppend)) =
        (fun t : Traj C n => (t.2.1, t.1)) ∘ Prod.snd := by
      funext p
      refine Prod.ext ?_ ?_ <;> (funext r; simp [trajAppend, finAppend_natAdd])
    rw [hc, probDist_prod_map_snd] at hcomp
    exact hcomp
  dl i j x y u v := by
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hmnR : ((m + n : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [experiment]
    rw [C.trajDist_concat i j x y, sum_map_eq, Fintype.sum_prod_type]
    have hsplit : ∀ (p : Traj C m) (q : Traj C n),
        (∑ r : Fin (m + n), C.d₁ ((C.trajAppend (p, q)).1 r)
          (concatEst u v (C.trajAppend (p, q)).2.2.1 r)) / ((m + n : ℕ) : ℝ) =
        ((∑ r : Fin m, C.d₁ (p.1 r) (u p.2.2.1 r)) +
         (∑ r : Fin n, C.d₁ (q.1 r) (v q.2.2.1 r))) / ((m + n : ℕ) : ℝ) := by
      intro p q
      congr 1
      rw [Fin.sum_univ_add]
      congr 1
      · refine sum_congr rfl fun r _ => ?_
        simp [trajAppend, concatEst, finAppend_castAdd]
      · refine sum_congr rfl fun r _ => ?_
        simp [trajAppend, concatEst, finAppend_natAdd]
    simp_rw [hsplit, ProbDist.prod, add_div, mul_add, sum_add_distrib]
    have h1 : (∑ p : Traj C m, ∑ q : Traj C n,
        (C.trajDist i x).pmf p * (C.trajDist j y).pmf q *
          ((∑ r : Fin m, C.d₁ (p.1 r) (u p.2.2.1 r)) / ((m + n : ℕ) : ℝ))) =
        (m : ℝ) * (∑ p : Traj C m, (C.trajDist i x).pmf p *
          ((∑ r : Fin m, C.d₁ (p.1 r) (u p.2.2.1 r)) / (m : ℝ))) / ((m + n : ℕ) : ℝ) := by
      have hpull : ∀ p : Traj C m,
          (∑ q : Traj C n, (C.trajDist i x).pmf p * (C.trajDist j y).pmf q *
            ((∑ r : Fin m, C.d₁ (p.1 r) (u p.2.2.1 r)) / ((m + n : ℕ) : ℝ))) =
          (C.trajDist i x).pmf p * ((∑ r : Fin m, C.d₁ (p.1 r) (u p.2.2.1 r)) / ((m + n : ℕ) : ℝ)) := by
        intro p
        calc
          _ = (∑ q : Traj C n, (C.trajDist j y).pmf q) *
              ((C.trajDist i x).pmf p * ((∑ r : Fin m, C.d₁ (p.1 r) (u p.2.2.1 r)) / ((m + n : ℕ) : ℝ))) := by
            rw [sum_mul]; refine sum_congr rfl fun q _ => by ring
          _ = _ := by rw [ProbDist.sum_one, one_mul]
      simp_rw [hpull]
      rw [mul_sum, sum_div]
      refine sum_congr rfl fun p _ => ?_
      field_simp [hmR, hmnR]
    have h2 : (∑ p : Traj C m, ∑ q : Traj C n,
        (C.trajDist i x).pmf p * (C.trajDist j y).pmf q *
          ((∑ r : Fin n, C.d₁ (q.1 r) (v q.2.2.1 r)) / ((m + n : ℕ) : ℝ))) =
        (n : ℝ) * (∑ q : Traj C n, (C.trajDist j y).pmf q *
          ((∑ r : Fin n, C.d₁ (q.1 r) (v q.2.2.1 r)) / (n : ℝ))) / ((m + n : ℕ) : ℝ) := by
      rw [sum_comm]
      have hpull : ∀ q : Traj C n,
          (∑ p : Traj C m, (C.trajDist i x).pmf p * (C.trajDist j y).pmf q *
            ((∑ r : Fin n, C.d₁ (q.1 r) (v q.2.2.1 r)) / ((m + n : ℕ) : ℝ))) =
          (C.trajDist j y).pmf q * ((∑ r : Fin n, C.d₁ (q.1 r) (v q.2.2.1 r)) / ((m + n : ℕ) : ℝ)) := by
        intro q
        calc
          _ = (∑ p : Traj C m, (C.trajDist i x).pmf p) *
              ((C.trajDist j y).pmf q * ((∑ r : Fin n, C.d₁ (q.1 r) (v q.2.2.1 r)) / ((m + n : ℕ) : ℝ))) := by
            rw [sum_mul]; refine sum_congr rfl fun p _ => by ring
          _ = _ := by rw [ProbDist.sum_one, one_mul]
      simp_rw [hpull]
      rw [mul_sum, sum_div]
      refine sum_congr rfl fun q _ => ?_
      field_simp [hnR, hmnR]
    rw [h1, h2, ← add_div]
  dr i j x y u v := by
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hmnR : ((m + n : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [experiment]
    rw [C.trajDist_concat i j x y, sum_map_eq, Fintype.sum_prod_type]
    have hsplit : ∀ (p : Traj C m) (q : Traj C n),
        (∑ r : Fin (m + n), C.d₂ ((C.trajAppend (p, q)).1 r)
          (concatEst u v (C.trajAppend (p, q)).2.2.2 r)) / ((m + n : ℕ) : ℝ) =
        ((∑ r : Fin m, C.d₂ (p.1 r) (u p.2.2.2 r)) +
         (∑ r : Fin n, C.d₂ (q.1 r) (v q.2.2.2 r))) / ((m + n : ℕ) : ℝ) := by
      intro p q
      congr 1
      rw [Fin.sum_univ_add]
      congr 1
      · refine sum_congr rfl fun r _ => ?_
        simp [trajAppend, concatEst, finAppend_castAdd]
      · refine sum_congr rfl fun r _ => ?_
        simp [trajAppend, concatEst, finAppend_natAdd]
    simp_rw [hsplit, ProbDist.prod, add_div, mul_add, sum_add_distrib]
    have h1 : (∑ p : Traj C m, ∑ q : Traj C n,
        (C.trajDist i x).pmf p * (C.trajDist j y).pmf q *
          ((∑ r : Fin m, C.d₂ (p.1 r) (u p.2.2.2 r)) / ((m + n : ℕ) : ℝ))) =
        (m : ℝ) * (∑ p : Traj C m, (C.trajDist i x).pmf p *
          ((∑ r : Fin m, C.d₂ (p.1 r) (u p.2.2.2 r)) / (m : ℝ))) / ((m + n : ℕ) : ℝ) := by
      have hpull : ∀ p : Traj C m,
          (∑ q : Traj C n, (C.trajDist i x).pmf p * (C.trajDist j y).pmf q *
            ((∑ r : Fin m, C.d₂ (p.1 r) (u p.2.2.2 r)) / ((m + n : ℕ) : ℝ))) =
          (C.trajDist i x).pmf p * ((∑ r : Fin m, C.d₂ (p.1 r) (u p.2.2.2 r)) / ((m + n : ℕ) : ℝ)) := by
        intro p
        calc
          _ = (∑ q : Traj C n, (C.trajDist j y).pmf q) *
              ((C.trajDist i x).pmf p * ((∑ r : Fin m, C.d₂ (p.1 r) (u p.2.2.2 r)) / ((m + n : ℕ) : ℝ))) := by
            rw [sum_mul]; refine sum_congr rfl fun q _ => by ring
          _ = _ := by rw [ProbDist.sum_one, one_mul]
      simp_rw [hpull]
      rw [mul_sum, sum_div]
      refine sum_congr rfl fun p _ => ?_
      field_simp [hmR, hmnR]
    have h2 : (∑ p : Traj C m, ∑ q : Traj C n,
        (C.trajDist i x).pmf p * (C.trajDist j y).pmf q *
          ((∑ r : Fin n, C.d₂ (q.1 r) (v q.2.2.2 r)) / ((m + n : ℕ) : ℝ))) =
        (n : ℝ) * (∑ q : Traj C n, (C.trajDist j y).pmf q *
          ((∑ r : Fin n, C.d₂ (q.1 r) (v q.2.2.2 r)) / (n : ℝ))) / ((m + n : ℕ) : ℝ) := by
      rw [sum_comm]
      have hpull : ∀ q : Traj C n,
          (∑ p : Traj C m, (C.trajDist i x).pmf p * (C.trajDist j y).pmf q *
            ((∑ r : Fin n, C.d₂ (q.1 r) (v q.2.2.2 r)) / ((m + n : ℕ) : ℝ))) =
          (C.trajDist j y).pmf q * ((∑ r : Fin n, C.d₂ (q.1 r) (v q.2.2.2 r)) / ((m + n : ℕ) : ℝ)) := by
        intro q
        calc
          _ = (∑ p : Traj C m, (C.trajDist i x).pmf p) *
              ((C.trajDist j y).pmf q * ((∑ r : Fin n, C.d₂ (q.1 r) (v q.2.2.2 r)) / ((m + n : ℕ) : ℝ))) := by
            rw [sum_mul]; refine sum_congr rfl fun p _ => by ring
          _ = _ := by rw [ProbDist.sum_one, one_mul]
      simp_rw [hpull]
      rw [mul_sum, sum_div]
      refine sum_congr rfl fun q _ => ?_
      field_simp [hnR, hmnR]
    rw [h1, h2, ← add_div]

end GeneralChannel

open Lean in
run_cmd do
  for n in #[``GeneralChannel.trajDist, ``GeneralChannel.experiment,
      ``GeneralChannel.nonempty_experiment, ``GeneralChannel.limited_experiment,
      ``GeneralChannel.reset_experiment] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
