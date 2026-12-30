import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.ComputeEval
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.ComputePoly
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardInfo
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardTopology
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! A total rational algorithm and its uniform certificates for the single-letter region. -/
namespace InfoTheory.PaperProofs.Dmbc
open Finset

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
abbrev Cell (I : Type) := (I → ℚ) × ℚ

def cellUnion (F : J → Cell I) : Set (I → ℝ) :=
  {R | ∃ j, R ∈ poly (fun i => ((F j).1 i : ℝ)) (F j).2}

def peak (F : J → Cell I) : ℚ :=
  univ.sup' univ_nonempty (fun j => (∑ i, (F j).1 i) + (F j).2)

theorem peak_correct (F : J → Cell I) (hv : ∀ j, ValidCell (F j)) :
    IsGreatest ((fun R => ∑ i, R i) '' cellUnion F) (peak F : ℝ) := by
  let p := fun j => (∑ i, (F j).1 i) + (F j).2
  have h (j : J) := poly_peak (B := fun i => ((F j).1 i : ℝ)) (c := (F j).2)
    (fun i => by exact_mod_cast (hv j).1 i) (by exact_mod_cast (hv j).2)
  constructor
  · obtain ⟨j,_,he⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty p
    obtain ⟨R,hR,hr⟩ := (h j).1
    exact ⟨R,⟨j,hR⟩,by rw [show peak F = p j from he]; simpa [p] using hr⟩
  rintro _ ⟨R,⟨j,hj⟩,rfl⟩
  have hl : p j ≤ peak F := le_sup' p (mem_univ j)
  exact ((h j).2 ⟨R,hj,rfl⟩).trans (by simpa [p] using Rat.cast_le (K := ℝ) |>.mpr hl)

def CoversWithin (A B : Set (I → ℝ)) (e : ℝ) :=
  ∀ R ∈ A, ∃ S ∈ B, ∀ i, |R i - S i| ≤ e

private theorem sums_close {A B : Set (I → ℝ)} {x y e : ℝ}
    (ha : IsGreatest ((fun R => ∑ i, R i) '' A) x)
    (hb : IsGreatest ((fun R => ∑ i, R i) '' B) y)
    (h : CoversWithin A B e) : x-y ≤ Fintype.card I * e := by
  obtain ⟨R,hR,rfl⟩ := ha.1
  obtain ⟨S,hS,hs⟩ := h R hR
  have hu : ∑ i, S i ≤ y := hb.2 ⟨S,hS,rfl⟩
  linarith [(abs_le.mp (sum_error hs)).2]

theorem certify {A : Set (I → ℝ)} {F : J → Cell I} {e : ℝ}
    (hc : IsCompact A) (hv : ∀ j, ValidCell (F j)) (he : 0 ≤ e)
    (h : CoversWithin A (cellUnion F) e) (g : CoversWithin (cellUnion F) A e) :
    |(peak F : ℝ) - sumCap A| ≤ Fintype.card I * e ∧
      Metric.hausdorffDist (cellUnion F) A ≤ e := by
  have hm := peak_correct F hv
  obtain ⟨S,hS,_⟩ := hm.1
  obtain ⟨R,hR,_⟩ := g S hS
  obtain ⟨T,hT,ht⟩ := hc.exists_isMaxOn ⟨R,hR⟩
    (show Continuous (fun R : I → ℝ => ∑ i, R i) by fun_prop).continuousOn
  have ht' : IsGreatest ((fun R => ∑ i, R i) '' A) (∑ i, T i) := by
    refine ⟨⟨T,hT,rfl⟩,?_⟩
    rintro _ ⟨U,hU,rfl⟩
    exact ht hU
  constructor
  · rw [sumCap,ht'.csSup_eq,abs_le]
    constructor <;> linarith [sums_close ht' hm h, sums_close hm ht' g]
  apply Metric.hausdorffDist_le_of_mem_dist he
  · intro X hX
    obtain ⟨Y,hY,hy⟩ := g X hX
    exact ⟨Y,hY,(dist_pi_le_iff he).mpr fun i => by rw [Real.dist_eq]; exact hy i⟩
  intro X hX
  obtain ⟨Y,hY,hy⟩ := h X hX
  exact ⟨Y,hY,(dist_pi_le_iff he).mpr fun i => by rw [Real.dist_eq]; exact hy i⟩

variable {Z X : Type} [Fintype Z] [Fintype X] [Nonempty Z]
  {Y : I → Type} [∀ i, Fintype (Y i)] [∀ i, Nonempty (Y i)]
  [DecidableEq X] [∀ i, DecidableEq (Y i)]

def dim (X : Type) (Y : I → Type) [Fintype X] [∀ i, Fintype (Y i)] : ℕ :=
  Fintype.card X + ∑ i, Fintype.card (Y i)

def mesh (m n : ℕ) := (m+1)*n*n

abbrev Nodes (Z X I : Type) [Fintype X] [Fintype I] (n : ℕ) :=
  Grid Z X (Fin (bound X I)) (mesh (bound X I) n)

def cells (p : Z × X → ℚ) (f : ∀ i, X → Y i) (n : ℕ) (a : Nodes Z X I n) : Cell I :=
  cell (fun i => ratPrivate n p (f i)) (ratCommon n p)
    (ratGain n p id (gridKernel a)) (fun i => ratGain n p (f i) (gridKernel a))

def accuracy (k w : ℕ) (ε : ℚ) : ℕ := ⌈8 * (k+1:ℚ) * w / ε⌉₊ + 1

def scale (Z X : Type) (Y : I → Type) [Fintype Z] [Fintype X] [∀ i, Fintype (Y i)] :=
  weight (Fintype.card Z) (bound X I) (dim X Y)

def solve [DecidableEq Z] (p : Z × X → ℚ) (f : ∀ i, X → Y i) (ε : ℚ) :=
  let n := accuracy (Fintype.card I) (scale Z X Y) ε
  let F := cells p f n
  (peak F, F)

private theorem id_push (q : X → ℝ) : pushRow id q = q := by
  classical
  funext x
  unfold pushRow
  rw [sum_eq_single x]
  · exact if_pos rfl
  · intro y _ h; exact if_neg h
  · simp

variable (μ : ProbDist (Z × X)) (f : ∀ i, X → Y i)
  {p : Z × X → ℚ} (hp : ∀ a, (p a:ℝ) = μ.pmf a)

private theorem good (a : ℝ × (I → ℝ)) (ha : a ∈ tuples μ f) (i : I) :
    0 ≤ a.2 i ∧ a.2 i ≤ a.1 := by
  obtain ⟨U,inst,K,hK,rfl⟩ := ha
  exact gains_bounds μ f K hK i

noncomputable def priv (μ : ProbDist (Z × X)) (f : ∀ i, X → Y i) :=
  fun i => truePrivate μ (f i)

include hp in
theorem node_error {n : ℕ} (hn : 0 < n) (j : Nodes Z X I n)
    (K : Z → X → Fin (bound X I) → ℝ) (hK : Valid K)
    (h : ∀ z x u, |liftKernel (gridKernel j) z x u - K z x u| ≤ (1/(n:ℝ))*(1/n))
    (hB : ∀ i, 0 ≤ priv μ f i) (hc : 0 ≤ trueCommon μ) :
    let a := thin (trueCommon μ) (gains μ f K)
    let e := (scale Z X Y : ℝ) * (1/n)
    (∀ i, |((cells p f n j).1 i : ℝ) - (priv μ f + a.2) i| ≤ 4*e) ∧
    |((cells p f n j).2 : ℝ) - (trueCommon μ - a.1)| ≤ 4*e := by
  have hy (i : I) : Fintype.card (Y i) ≤ dim X Y :=
    le_trans (single_le_sum (f := fun i => Fintype.card (Y i))
      (fun _ _ => Nat.zero_le _) (mem_univ i)) (Nat.le_add_left _ _)
  apply cell_error hB hc (gains_bounds μ f K hK)
  · intro i; exact private_error hp hn (f i) _ _ (hy i)
  · exact common_error hp hn _ _
  · have hg := gain_error hp hn id (dim X Y) (Nat.le_add_right _ _) _ _ (grid_valid j) hK h
    simpa only [trueGain,trueBase,id_push,gains,base,residual,Prod.fst_sub,Prod.fst_sum,
      entVec,Fintype.card_fin,scale] using hg
  intro i
  have hg := gain_error hp hn (f i) (dim X Y) (hy i) _ _ (grid_valid j) hK h
  simpa only [trueGain,trueBase,gains,base,residual,Prod.snd_sub,Prod.snd_sum,
    Pi.sub_apply,Finset.sum_apply,entVec,Fintype.card_fin,scale] using hg

private theorem fine_mesh {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ((Fintype.card (Fin m) : ℝ) + 1) / mesh m n = 1/(n:ℝ) * (1/n) := by
  rw [Fintype.card_fin,mesh]
  push_cast
  field_simp

theorem cells_valid (p : Z × X → ℚ) (n : ℕ) (j : Nodes Z X I n) :
    ValidCell (cells p f n j) := cell_valid _ _ _ _

variable [DecidableEq Z]

include hp in
theorem grid_matches {n : ℕ} (hn : 0 < n)
    (hB : ∀ i, 0 ≤ priv μ f i) (hc : 0 ≤ trueCommon μ) :
    let e := 2 * (4 * ((scale Z X Y : ℝ) * (1/n)))
    let A := region (priv μ f) (trueCommon μ) (tuples μ f)
    CoversWithin A (cellUnion (cells p f n)) e ∧ CoversWithin (cellUnion (cells p f n)) A e := by
  dsimp only
  rw [thinning_region _ hc (convex_tuples μ f) (tuples_zero μ f) (good μ f)]
  have hev : 0 ≤ 4 * ((scale Z X Y : ℝ) * (1/n)) := by positivity
  have hv (j : Nodes Z X I n) :
      (∀ i, (0:ℝ) ≤ (cells p f n j).1 i) ∧ (0:ℝ) ≤ (cells p f n j).2 := by
    have h := cells_valid f p n j
    exact ⟨fun i => by exact_mod_cast h.1 i,by exact_mod_cast h.2⟩
  constructor
  · rintro R ⟨a,ha,hR⟩
    obtain ⟨K,hK,rfl⟩ := (mem_tuples_iff μ f a).mp ha
    have hm : 0 < mesh (bound X I) n := by unfold mesh; positivity
    obtain ⟨j,hj⟩ := grid_covers hm K hK
    simp only [fine_mesh hn] at hj
    obtain ⟨h1,h2⟩ := node_error μ f hp hn j K hK hj hB hc
    obtain ⟨S,hS,hs⟩ := poly_perturb (hv j).2 (sub_nonneg.mpr (min_le_right _ _))
      hev (hv j).1 (fun i => by rw [abs_sub_comm]; exact h1 i)
      (by rw [abs_sub_comm]; exact h2) hR
    exact ⟨S,⟨j,hS⟩,hs⟩
  rintro S ⟨j,hS⟩
  let K := liftKernel (gridKernel j)
  have hK : Valid K := grid_valid j
  have he : ∀ z x u, |liftKernel (gridKernel j) z x u - K z x u| ≤ (1/(n:ℝ))*(1/n) := by
    intro z x u; rw [show liftKernel (gridKernel j) = K from rfl,sub_self,abs_zero]; positivity
  obtain ⟨h1,h2⟩ := node_error μ f hp hn j K hK he hB hc
  have hn' (i) : 0 ≤ (priv μ f + (thin (trueCommon μ) (gains μ f K)).2) i :=
    add_nonneg (hB i) (mul_nonneg (retain_nonneg hc (gains_nonneg μ f K hK))
      (gains_bounds μ f K hK i).1)
  obtain ⟨R,hR,hr⟩ := poly_perturb (sub_nonneg.mpr (min_le_right _ _)) (hv j).2 hev
    hn' h1 h2 hS
  exact ⟨R,⟨gains μ f K,⟨_,_,K,hK,rfl⟩,hR⟩,hr⟩

private theorem precision {ε : ℚ} (hε : 0 < ε) (k w : ℕ) :
    let n := accuracy k w ε
    let e := 2 * (4 * ((w : ℝ) * (1/n)))
    (k:ℝ) * e ≤ ε ∧ e ≤ ε := by
  intro n e
  have hp : (0:ℝ) < ε := by exact_mod_cast hε
  have hn : 0 < n := Nat.succ_pos _
  have h : 8 * (k+1:ℚ) * w / ε ≤ (n:ℚ) :=
    (Nat.le_ceil _).trans (by unfold n accuracy; push_cast; linarith)
  have h' : 8 * (k+1:ℝ) * w ≤ n * (ε:ℝ) := by exact_mod_cast (div_le_iff₀ hε).mp h
  have ht : ((k:ℝ)+1) * e ≤ ε := by unfold e; field_simp; linarith
  have he : 0 ≤ e := by unfold e; positivity
  constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) he]

/- Total rational computation. The finite output table indexes a union of
polymatroids. On finite products of reals, Lean's product metric is the sup metric. -/
include hp in
theorem solve_correct {ε : ℚ} (hε : 0 < ε)
    (hB : ∀ i, 0 ≤ priv μ f i) (hc : 0 ≤ trueCommon μ) :
    let out := solve p f ε
    let A := region (priv μ f) (trueCommon μ) (tuples μ f)
    (∀ j, ValidCell (out.2 j)) ∧ |(out.1 : ℝ) - sumCap A| ≤ ε ∧
      Metric.hausdorffDist (cellUnion out.2) A ≤ ε := by
  let n := accuracy (Fintype.card I) (scale Z X Y) ε
  have hn : 0 < n := Nat.succ_pos _
  obtain ⟨h,g⟩ := grid_matches μ f hp hn hB hc
  obtain ⟨hx,hy⟩ := certify (compact_region (isCompact_tuples μ f)) (cells_valid f p n)
    (by positivity) h g
  obtain ⟨he,he'⟩ := precision hε (Fintype.card I) (scale Z X Y)
  exact ⟨cells_valid f p n,hx.trans he,hy.trans he'⟩

run_cmd do
  for result in #[``solve_correct, ``peak_correct] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.Dmbc

