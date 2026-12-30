import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Shift

/-! # Periodic-code mixtures for general constant-shift demands -/
noncomputable section
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.General
open Finset Shift
open InfoTheory.PaperProofs.SymbolPairFCC (shift_sum)
open scoped Classical

structure Cycle where
  n : ℕ
  hn : 0 < n
  raw : ℕ → Bool → Bool

def Cycle.read (s : Cycle) (i : ℕ) (a : Bool) := s.raw (i%s.n) a
def Cycle.Binary (s : Cycle) := ∀ i, s.read i true = s.read i false
def Cycle.dist (s : Cycle) (j : ℕ) (a b : Bool) :=
  (∑ i ∈ range s.n, delta (s.read i a) (s.read (i+j) b)) / (s.n:ℝ)
structure Atom where
  s : Cycle
  w : ℝ
  hw : 0 ≤ w
abbrev Mix := List Atom
def mass (L : Mix) := (L.map fun p => p.w).sum
def score (L : Mix) (j : ℕ) (a b : Bool) :=
  (L.map fun p => p.w*p.s.dist j a b).sum
def Binary (L : Mix) := ∀ p ∈ L, p.s.Binary
def Feasible (H : ℕ) (g : ℕ → ℝ) (α : ℝ) (L : Mix) :=
  ∀ j ∈ Icc 1 H, g j ≤ score L j false false ∧ g j ≤ score L j true true ∧
    g j + α ≤ score L j true false ∧ max 0 (g j - α) ≤ score L j false true
def thermometer : Cycle := ⟨1,by decide,fun _ a => a⟩
def Base (H : ℕ) (g : ℕ → ℝ) :=
  {r | ∃ L : Mix, Binary L ∧ (∀ j ∈ Icc 1 H, g j ≤ score L j false false) ∧ mass L = r}
def Coupled (H : ℕ) (g : ℕ → ℝ) (α : ℝ) :=
  {r | ∃ L : Mix, Feasible H g α L ∧ mass L = r}
def Separated (H : ℕ) (g : ℕ → ℝ) (α : ℝ) :=
  {r | ∃ L : Mix, Binary L ∧ ∃ q : ℝ, ∃ hq : 0 ≤ q,
    Feasible H g α (⟨thermometer,q,hq⟩::L) ∧ q+mass L = r}
def Optimal (H : ℕ) (g y : ℕ → ℝ) := (∀ j ∈ Icc 1 H, 0 ≤ y j) ∧
    (∀ s : Cycle, s.Binary → (∑ j ∈ Icc 1 H, y j * s.dist j false false) ≤ 1) ∧
    (∑ j ∈ Icc 1 H, y j*g j) = sInf (Base H g)

variable {H : ℕ} {g y : ℕ → ℝ} {α : ℝ} {L : Mix}

theorem Cycle.period (s : Cycle) (i : ℕ) : s.read (i+s.n) = s.read i := by
  funext a
  simp [read]

theorem Cycle.reindex (s : Cycle) (i j : ℕ) (a b : Bool) :
    (∑ t ∈ range s.n, delta (s.read (t+i) a) (s.read (t+(i+j)) b)) =
      s.dist j a b * s.n := by
  have hn : (s.n:ℝ) ≠ 0 := (Nat.cast_pos.mpr s.hn).ne'
  rw [dist, div_mul_cancel₀ _ hn]
  simp only [← Nat.add_assoc]
  apply shift_sum (fun k => delta (s.read k a) (s.read (k+j) b))
  intro k
  rw [s.period, Nat.add_right_comm,s.period]

theorem Cycle.dist_nonneg (s : Cycle) (j : ℕ) (a b : Bool) : 0 ≤ s.dist j a b := by
  exact div_nonneg (sum_nonneg fun _ _ => by unfold delta; split <;> norm_num) (Nat.cast_nonneg _)

theorem Cycle.dist_le (s : Cycle) (j : ℕ) (a b : Bool) : s.dist j a b ≤ 1 := by
  apply (div_le_one (Nat.cast_pos.mpr s.hn)).mpr
  have h := sum_le_sum (s := range s.n) (f := fun i => delta (s.read i a) (s.read (i+j) b))
    (g := fun _ => (1:ℝ)) (fun _ _ => by unfold delta; split <;> norm_num)
  simpa using h

theorem Cycle.constant (s : Cycle) (hs : s.Binary) (j : ℕ) (a b : Bool) :
    s.dist j a b = s.dist j false false := by
  unfold Cycle.Binary at hs
  cases a <;> cases b <;> simp [dist,hs]

theorem binary_score (h : Binary L) (j : ℕ) (a b : Bool) :
    score L j a b = score L j false false := by
  unfold score
  congr 1
  exact List.map_congr_left fun p hp => congrArg (p.w * ·) (p.s.constant (h _ hp) j a b)

theorem score_nonneg (L : Mix) (j : ℕ) (a b : Bool) : 0 ≤ score L j a b := by
  induction L with
  | nil => simp [score]
  | cons p L ih =>
    exact add_nonneg (mul_nonneg p.hw (p.s.dist_nonneg j a b)) ih

theorem score_le (L : Mix) (j : ℕ) (a b : Bool) : score L j a b ≤ mass L := by
  induction L with
  | nil => simp [score,mass]
  | cons p L ih =>
    exact add_le_add (mul_le_of_le_one_right p.hw (p.s.dist_le j a b)) ih

theorem coupled_bdd : BddBelow (Coupled H g α) := by
  refine ⟨0,?_⟩
  rintro _ ⟨L,_,rfl⟩
  exact (score_nonneg L 0 false false).trans (score_le L 0 false false)

theorem subfamily : Separated H g α ⊆ Coupled H g α := by
  rintro _ ⟨L,_,q,hq,hf,rfl⟩
  exact ⟨_,hf,rfl⟩

theorem sep_bdd : BddBelow (Separated H g α) :=
  coupled_bdd.mono subfamily

theorem thermometer_dist (j : ℕ) (a b : Bool) : thermometer.dist j a b = delta a b := by
  simp [thermometer,Cycle.dist,Cycle.read]

theorem add_therm {r : ℝ} (hr : r ∈ Base H g) (ha : 0 < α) :
    α+r ∈ Separated H g α := by
  obtain ⟨L,hL,hd,rfl⟩ := hr
  refine ⟨L,hL,α,ha.le,?_,rfl⟩
  intro j hj
  have h0 := hd j hj
  have hn := score_nonneg L j false false
  have he (a b : Bool) : score (⟨thermometer,α,ha.le⟩::L) j a b =
      α*delta a b + score L j false false := by
    change α*thermometer.dist j a b + score L j a b = _
    rw [thermometer_dist,binary_score hL]
  simp only [he,delta]
  norm_num
  constructor
  · exact h0
  repeat' first | apply And.intro | linarith

theorem base_nonempty (hg : ∀ j ∈ Icc 1 H, 0 ≤ g j) : (Base H g).Nonempty := by
  let s : Cycle := ⟨H+1,by omega,fun i _ => decide (i=0)⟩
  let B := ∑ j ∈ Icc 1 H, g j
  have hb : 0 ≤ B := sum_nonneg hg
  let a : Atom := ⟨s,B*(H+1:ℝ),by positivity⟩
  refine ⟨_,[a],?_,?_,rfl⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst p
    exact fun _ => rfl
  intro j hj
  obtain ⟨hj1,hjH⟩ := mem_Icc.mp hj
  let f := fun i => delta (s.read i false) (s.read (i+j) false)
  have hx : 1 ≤ ∑ i ∈ range s.n, f i := by
    have hz : f 0 = 1 := by
      simp [f,s,delta,Cycle.read,Nat.mod_eq_of_lt (show j < H+1 by omega),Nat.ne_of_gt hj1]
    rw [← hz]
    exact single_le_sum (f := f) (fun i _ => by unfold f delta; split <;> norm_num)
      (mem_range.mpr s.hn)
  have hd := (single_le_sum hg hj).trans (le_mul_of_one_le_right hb hx)
  simp only [score,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  change g j ≤ B*(H+1:ℝ)*((∑ i ∈ range s.n, f i)/((H+1:ℕ):ℝ))
  rw [Nat.cast_add,Nat.cast_one,mul_assoc,mul_div_cancel₀ _ (by positivity)]
  exact hd

theorem sep_upper (hg : ∀ j ∈ Icc 1 H, 0 ≤ g j) (ha : 0 < α) :
    sInf (Separated H g α) ≤ α + sInf (Base H g) := by
  rw [← sub_le_iff_le_add']
  refine le_csInf (base_nonempty hg) ?_
  intro r hr
  exact sub_le_iff_le_add'.mpr (csInf_le sep_bdd (add_therm hr ha))

theorem conclude (hg : ∀ j ∈ Icc 1 H, 0 ≤ g j) (ha : 0 < α)
    (lower : ∀ L : Mix, Feasible H g α L → α+sInf (Base H g) ≤ mass L) :
    sInf (Coupled H g α) = sInf (Separated H g α) ∧
    sInf (Separated H g α) = α+sInf (Base H g) := by
  obtain ⟨r,hr⟩ := base_nonempty hg
  have h1 := csInf_le_csInf (coupled_bdd (H := H) (g := g) (α := α))
    ⟨_,add_therm hr ha⟩ subfamily
  have h2 := sep_upper hg ha
  have h3 : α+sInf (Base H g) ≤ sInf (Coupled H g α) := by
    refine le_csInf ⟨_,subfamily (add_therm hr ha)⟩ ?_
    rintro _ ⟨L,hL,rfl⟩
    exact lower L hL
  exact ⟨le_antisymm h1 (h2.trans h3),le_antisymm h2 (h3.trans h1)⟩

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.General
end
