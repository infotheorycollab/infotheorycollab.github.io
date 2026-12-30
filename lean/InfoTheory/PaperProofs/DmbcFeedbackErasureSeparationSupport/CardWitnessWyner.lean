import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardWitnessLower

namespace InfoTheory.PaperProofs.Dmbc.Witness
noncomputable section
open Finset Bridge Solutions.WiretapWithFeedbackCapacitySupport
open scoped Classical
variable {Z : Type} [Fintype Z] (p : ProbDist Z)

def signal (u : Bool) : ProbDist Bool where
  pmf b := if u = b then 3/4 else 1/4
  nonneg b := by split <;> norm_num
  sum_one := by cases u <;> norm_num

def branch (u : Bool) := (signal u).prod (signal u)

def mix := extend (fair.prod p) (fun a => branch a.1)

theorem signal_entropy (u : Bool) : shannonEntropy (signal u) = binaryEntropy (1/4) := by
  have he : (1:ℝ) - 1/4 = 3/4 := by norm_num
  rw [binaryEntropy,he]
  cases u <;> simp [shannonEntropy,signal,add_comm]

theorem generated :
    (mix p).map (fun w => (w.1.2,w.2)) = p.prod D38 := by
  apply Known.Operational.probDist_eq_of_pmf
  rintro ⟨z,b⟩
  simp only [ProbDist.map,Fintype.sum_prod_type,Prod.mk.injEq]
  have h (u : Bool) : (∑ z', ∑ a : Bool, ∑ b' : Bool,
      if z' = z ∧ a = b.1 ∧ b' = b.2 then (mix p).pmf ((u,z'),a,b') else 0) =
      (mix p).pmf ((u,z),b) := by
    rw [sum_eq_single z]
    · rcases b with ⟨a,b⟩; cases a <;> cases b <;> simp
    · intro z' _ h
      simp [h]
    · simp
  simp only [h,Fintype.sum_bool,mix,extend_pmf,ProbDist.prod,fair_pmf,branch,D38,dsbs]
  rcases b with ⟨a,b⟩
  cases a <;> cases b <;> simp [signal] <;> ring

theorem mix_hc {W : Type} [Fintype W] (g : BB → W) (v : ℝ)
    (hv : ∀ u, shannonEntropy ((branch u).map g) = v) :
    Hc (mix p) (fun w => g w.2) Prod.fst = v := by
  have h := map_extend (fair.prod p) (fun a => branch a.1) (fun a => a) (fun _ => g)
    (fun a => (branch a.1).map g) (fun _ => rfl)
  rw [map_identity] at h
  have he := condEntropy_extend (fair.prod p) (fun a => (branch a.1).map g)
  rw [← h,map_comp_eq] at he
  simp only [hv,← sum_mul,(fair.prod p).sum_one,one_mul] at he
  exact he

theorem price_attained :
    ∃ a ∈ tuples (Y := fun _ => Bool) (p.prod D38) proj,
      T a = Pair.J (Y := fun _ => Bool) (p.prod D38) proj ∧ a.1 = cost := by
  let x := fun w : (Bool × Z) × BB => w.2
  let z := fun w : (Bool × Z) × BB => w.1.2
  let u := fun w : (Bool × Z) × BB => w.1.1
  have h := hc_mem_tuples (Y := fun _ => Bool) (mix p) z x _ (generated p) u proj
  have hb := base_eq (Y := fun _ => Bool) (mix p) z x proj
  rw [show (mix p).map (fun w => (z w,x w)) = _ from generated p, dsbs_base] at hb
  have he : Hc (mix p) x z = 1 + binaryEntropy (3/8) := (congrArg Prod.fst hb).symm
  have hi (i) : Hc (mix p) (fun w => proj i (x w)) z = 1 := (congrFun (congrArg Prod.snd hb) i).symm
  have hj : Hc (mix p) x (fun w => (u w,z w)) = 2 * binaryEntropy (1/4) := by
    exact mix_hc p id _ fun b => by rw [map_id',branch,shannonEntropy_prod,signal_entropy,two_mul]
  have hk (i) : Hc (mix p) (fun w => proj i (x w)) (fun w => (u w,z w)) =
      binaryEntropy (1/4) := by
    apply mix_hc p (proj i)
    intro b
    cases i
    · change shannonEntropy (((signal b).prod (signal b)).map Prod.fst) = _
      rw [Known.Operational.map_fst_eq_fst,prod_fst',signal_entropy]
    · change shannonEntropy (((signal b).prod (signal b)).map Prod.snd) = _
      rw [Known.Operational.map_snd_eq_snd,prod_snd',signal_entropy]
  refine ⟨_,h,?_,?_⟩
  · rw [dsbs_J]
    simp only [T,Fintype.sum_bool,hi,hk,he,hj]
    ring
  · simp only [cost,he,hj]

theorem wyner_exact :
    wyner (tuples (Y := fun _ => Bool) (p.prod D38) proj)
      (Pair.J (Y := fun _ => Bool) (p.prod D38) proj) = cost := by
  apply IsLeast.csInf_eq
  obtain ⟨a,ha,ht,he⟩ := price_attained p
  refine ⟨⟨a,⟨ha,ht⟩,he⟩,?_⟩
  rintro _ ⟨b,⟨hb,he'⟩,rfl⟩
  exact price_lower p hb he'

open Lean in
run_cmd do
  for decl in [``generated, ``price_attained, ``wyner_exact] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end
end InfoTheory.PaperProofs.Dmbc.Witness
