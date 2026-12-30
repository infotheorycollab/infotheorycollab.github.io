import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationBranchMax
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationProductFace

/-! # Constant-auxiliary and product encoder roles in the finite BSSC charts -/

open scoped BigOperators Topology
open Filter

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Problems.BinarySkewSymmetricBc

/-- The two deterministic one-letter Marton branches. -/
inductive BsscBranch
  | y
  | z

def BsscBranch.U : BsscBranch → Type
  | .y => Bool
  | .z => PUnit

def BsscBranch.V : BsscBranch → Type
  | .y => PUnit
  | .z => Bool

instance (r : BsscBranch) : Fintype r.U := by cases r <;> unfold BsscBranch.U <;> infer_instance
instance (r : BsscBranch) : Fintype r.V := by cases r <;> unfold BsscBranch.V <;> infer_instance

def BsscBranch.encodeU : (r : BsscBranch) → Bool → r.U
  | .y, x => x
  | .z, _ => ()

def BsscBranch.encodeV : (r : BsscBranch) → Bool → r.V
  | .y, _ => ()
  | .z, x => x

private lemma bssc_pstar_bounds : q_a (1 / 2) ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
  (D_a_unique_max (a := 1 / 2) (by norm_num) (by norm_num)).1

/-- The algebraic BSSC center prior, or its mirror, for each active branch. -/
noncomputable def BsscBranch.centerPrior : BsscBranch → ProbDist Bool
  | .y => ProbDist.bernoulli (q_a (1 / 2)) bssc_pstar_bounds.1.le
      (bssc_pstar_bounds.2.le.trans (by norm_num))
  | .z => ProbDist.bernoulli (1 - q_a (1 / 2)) (by linarith [bssc_pstar_bounds.2])
      (by linarith [bssc_pstar_bounds.1])

lemma bssc_centerPrior_strictSupport (r : BsscBranch) (b : Bool) : 0 < r.centerPrior.pmf b := by
  cases r <;> cases b <;> simp [BsscBranch.centerPrior, ProbDist.bernoulli] <;>
    linarith [bssc_pstar_bounds.1, bssc_pstar_bounds.2]

private lemma bssc_both_pmf_eq_of_true {p q : ProbDist Bool} (h : p.pmf true = q.pmf true) : p = q := by
  have hp := p.sum_one
  have hq := q.sum_one
  rw [Fintype.sum_bool] at hp hq
  refine probDist_eq_of_pmf_eq fun b => ?_
  cases b
  · linarith
  · exact h

/-- The center prior of each branch is its unique scalar maximizer. -/
theorem bssc_center_branchChart_unique (hGJNW : GengJogNairWang13 binarySkewSymmetricBC)
    (r : BsscBranch) (p : ChartLaw Bool) (hne : p ≠ ProbDist.toChartLaw r.centerPrior) :
    branchChartValue binarySkewSymmetricBC (1 / 2) (fun _ => 0) r.encodeU r.encodeV p <
      branchChartValue binarySkewSymmetricBC (1 / 2) (fun _ => 0) r.encodeU r.encodeV
        (ProbDist.toChartLaw r.centerPrior) := by
  obtain ⟨p₁, p₂, hp₁, hp₂, h₁, h₂⟩ := bssc_two_branch_prior_unique hGJNW
  have e₁ : p₁ = BsscBranch.y.centerPrior := bssc_both_pmf_eq_of_true hp₁
  have e₂ : p₂ = BsscBranch.z.centerPrior := bssc_both_pmf_eq_of_true hp₂
  have hne' : ChartLaw.toProbDist p ≠ r.centerPrior := fun h =>
    hne (Subtype.ext (congrArg ProbDist.pmf h))
  cases r
  · rw [e₁] at h₁
    exact h₁ _ hne'
  · rw [e₂] at h₂
    exact h₂ _ hne'

/-- A product of one-letter branch assignments on an encoder table.
An auxiliary injection permits constant branches and restricted input
supports in the same representation. -/
structure BsscProductEncoding {U V : Type*} (f : U → V → Bool × Bool) where
  first : BsscBranch
  second : BsscBranch
  labelU : U → first.U × second.U
  labelV : V → first.V × second.V
  injectiveU : Function.Injective labelU
  injectiveV : Function.Injective labelV
  pointsU : ∀ u v, labelU u = (first.encodeU (f u v).1, second.encodeU (f u v).2)
  pointsV : ∀ u v, labelV v = (first.encodeV (f u v).1, second.encodeV (f u v).2)

/-- One row and no duplicate columns gives the constant-`U` branch. -/
def bsscProductEncoding_oneRow {U V : Type*} [Subsingleton U] (u₀ : U) (f : U → V → Bool × Bool)
    (hInj : Function.Injective (f u₀)) : BsscProductEncoding f where
  first := .z
  second := .z
  labelU _ := ((), ())
  labelV v := f u₀ v
  injectiveU := by intro u u' _; exact Subsingleton.elim u u'
  injectiveV := hInj
  pointsU _ _ := rfl
  pointsV u v := by rw [Subsingleton.elim u u₀]; rfl

/-- One column and no duplicate rows gives the constant-`V` branch. -/
def bsscProductEncoding_oneColumn {U V : Type*} [Subsingleton V] (v₀ : V) (f : U → V → Bool × Bool)
    (hInj : Function.Injective (fun u => f u v₀)) : BsscProductEncoding f where
  first := .y
  second := .y
  labelU u := f u v₀
  labelV _ := ((), ())
  injectiveU := hInj
  injectiveV := by intro v v' _; exact Subsingleton.elim v v'
  pointsU u v := by rw [Subsingleton.elim v v₀]; rfl
  pointsV _ _ := rfl

/-- Product tables with the first coordinate in the row label. -/
def bsscProductEncoding_direct {U V : Type*} (x₁ : U ↪ Bool) (x₂ : V ↪ Bool) :
    BsscProductEncoding (fun u v => (x₁ u, x₂ v)) where
  first := .y
  second := .z
  labelU u := (x₁ u, ())
  labelV v := ((), x₂ v)
  injectiveU := by intro u u' h; exact x₁.injective (congrArg Prod.fst h)
  injectiveV := by intro v v' h; exact x₂.injective (congrArg Prod.snd h)
  pointsU _ _ := rfl
  pointsV _ _ := rfl

/-- Product tables with the first coordinate in the column label. -/
def bsscProductEncoding_cross {U V : Type*} (x₁ : V ↪ Bool) (x₂ : U ↪ Bool) :
    BsscProductEncoding (fun u v => (x₁ v, x₂ u)) where
  first := .z
  second := .y
  labelU u := ((), x₂ u)
  labelV v := (x₁ v, ())
  injectiveU := by intro u u' h; exact x₂.injective (congrArg Prod.snd h)
  injectiveV := by intro v v' h; exact x₁.injective (congrArg Prod.fst h)
  pointsU _ _ := rfl
  pointsV _ _ := rfl

/-- A role represents the actual encoder objective on its induced physical
prior, for all channel parameters. -/
theorem BsscProductEncoding.objective_eq {U V : Type*} [Fintype U] [Fintype V]
    {f : U → V → Bool × Bool} (role : BsscProductEncoding f)
    (T : BroadcastChannel (Bool × Bool) (Bool × Bool) (Bool × Bool))
    (α : ℝ) (b : Bool × Bool → ℝ) (P : ProbDist (U × V)) :
    let Q := P.map (fun uv => f uv.1 uv.2)
    dualFuncG T α b (P.map (fun uv => (uv.1, uv.2, f uv.1 uv.2))) =
      dualFuncG T α b (Q.map (fun x => ((role.first.encodeU x.1, role.second.encodeU x.2),
        (role.first.encodeV x.1, role.second.encodeV x.2), x))) := by
  intro Q
  let old := P.map (fun uv => (uv.1, uv.2, f uv.1 uv.2))
  have h := dualFuncG_map_aux_injective T α b old role.labelU role.labelV role.injectiveU role.injectiveV
  rw [← h]
  congr 1
  simp only [old, Q, Bridge.map_comp_eq, Function.comp_def]
  congr 1
  funext uv
  rw [role.pointsU uv.1 uv.2, role.pointsV uv.1 uv.2]

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  for declaration in
      [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_center_branchChart_unique,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.BsscProductEncoding.objective_eq] do
    let axioms ← collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
