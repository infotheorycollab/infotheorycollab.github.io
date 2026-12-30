import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.LlloyInner
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.XorGeneral
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.EchoTests
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Known.Operational EntropyChain GeneralChannel
open scoped Classical

namespace Xor

private def fin2ToBool (i : Fin 2) : Bool := decide (i.1 = 1)
private def boolToFin2 (b : Bool) : Fin 2 := if b then 1 else 0

private theorem fin2ToBool_boolToFin2 (b : Bool) : fin2ToBool (boolToFin2 b) = b := by
  cases b <;> decide

private theorem boolToFin2_fin2ToBool (i : Fin 2) : boolToFin2 (fin2ToBool i) = i := by
  fin_cases i <;> decide

private theorem fin2ToBool_inj : Function.Injective fin2ToBool := by
  intro a b h
  rw [← boolToFin2_fin2ToBool a, ← boolToFin2_fin2ToBool b, h]

private def constStrat1 (b : Bool) : Strat (Bool × Bool) Bool 1 := fun _ _ => b

private abbrev strat1ToBool {α β : Type} (k : Strat α β 1) : β := k 0 Fin.elim0

private theorem strat1ToBool_inj {α β : Type} : Function.Injective (strat1ToBool (α := α) (β := β)) := by
  intro k1 k2 h
  funext i hist
  fin_cases i
  have hh : hist = Fin.elim0 := funext fun j => Fin.elim0 j
  rw [hh]; exact h

private theorem strat1ToBool_constStrat1 (b : Bool) : strat1ToBool (constStrat1 b) = b := rfl

/-- Explicit LLLOY inner-bound witness achieving (0, 0, 0, 0) on the binary XOR-AND
ISAC MAC: U, V_{1,p}, V_{2,p} constant, U_j = X_j ~ Bern(1/2), V_{j,c} = A_j. -/
def xorOriginLaw : LlloyLaw general 1 where
  nU := 1
  nU₁ := 2
  nU₂ := 2
  nV₁c := 2
  nV₁p := 1
  nV₂c := 2
  nV₂p := 1
  pU := ProbDist.uniform
  pU₁ := fun _ => ProbDist.uniform
  pU₂ := fun _ => ProbDist.uniform
  pK₁ := fun p => diracDist (constStrat1 (fin2ToBool p.2))
  pK₂ := fun p => diracDist (constStrat1 (fin2ToBool p.2))
  pV₁ := fun p => diracDist (boolToFin2 (p.2.2.2.2 0).1, 0)
  pV₂ := fun p => diracDist (boolToFin2 (p.2.2.2.2 0).1, 0)
  est₁ := fun _ _ z₁ v₂c _ => ((z₁ 0).1, fin2ToBool v₂c)
  est₂ := fun _ _ z₂ v₁c _ => (fin2ToBool v₁c, (z₂ 0).1)

private abbrev originProj (ω : xorOriginLaw.Sample) : Pair × Pair :=
  ((fin2ToBool (xorOriginLaw.u₁ ω), fin2ToBool (xorOriginLaw.u₂ ω)), xorOriginLaw.s ω 0)

private theorem origin_pmf_pos {ω : xorOriginLaw.Sample} (h : xorOriginLaw.joint.pmf ω ≠ 0) :
    xorOriginLaw.k₁ ω = constStrat1 (fin2ToBool (xorOriginLaw.u₁ ω)) ∧
    xorOriginLaw.k₂ ω = constStrat1 (fin2ToBool (xorOriginLaw.u₂ ω)) ∧
    xorOriginLaw.y ω 0 = output (fin2ToBool (xorOriginLaw.u₁ ω), fin2ToBool (xorOriginLaw.u₂ ω)) ∧
    xorOriginLaw.z₁ ω 0 = ((xorOriginLaw.s ω 0).1, fin2ToBool (xorOriginLaw.u₂ ω)) ∧
    xorOriginLaw.z₂ ω 0 = ((xorOriginLaw.s ω 0).2, fin2ToBool (xorOriginLaw.u₁ ω)) ∧
    xorOriginLaw.v₁c ω = boolToFin2 (xorOriginLaw.s ω 0).1 ∧
    xorOriginLaw.v₂c ω = boolToFin2 (xorOriginLaw.s ω 0).2 := by
  have hv2_ne : (xorOriginLaw.pV₂ (xorOriginLaw.u ω, xorOriginLaw.u₁ ω, xorOriginLaw.u₂ ω,
      xorOriginLaw.k₂ ω, xorOriginLaw.z₂ ω)).pmf (xorOriginLaw.v₂c ω, xorOriginLaw.v₂p ω) ≠ 0 :=
    right_ne_zero_of_mul h
  have hL6 := left_ne_zero_of_mul h
  have hv1_ne : (xorOriginLaw.pV₁ (xorOriginLaw.u ω, xorOriginLaw.u₁ ω, xorOriginLaw.u₂ ω,
      xorOriginLaw.k₁ ω, xorOriginLaw.z₁ ω)).pmf (xorOriginLaw.v₁c ω, xorOriginLaw.v₁p ω) ≠ 0 :=
    right_ne_zero_of_mul hL6
  have hL5 := left_ne_zero_of_mul hL6
  have htr_ne : (general.trajDist (xorOriginLaw.k₁ ω) (xorOriginLaw.k₂ ω)).pmf (xorOriginLaw.traj ω) ≠ 0 :=
    right_ne_zero_of_mul hL5
  have hL4 := left_ne_zero_of_mul hL5
  have hk2_ne : (xorOriginLaw.pK₂ (xorOriginLaw.u ω, xorOriginLaw.u₂ ω)).pmf (xorOriginLaw.k₂ ω) ≠ 0 :=
    right_ne_zero_of_mul hL4
  have hL3 := left_ne_zero_of_mul hL4
  have hk1_ne : (xorOriginLaw.pK₁ (xorOriginLaw.u ω, xorOriginLaw.u₁ ω)).pmf (xorOriginLaw.k₁ ω) ≠ 0 :=
    right_ne_zero_of_mul hL3
  have hk1 : xorOriginLaw.k₁ ω = constStrat1 (fin2ToBool (xorOriginLaw.u₁ ω)) := by
    simp only [xorOriginLaw, diracDist] at hk1_ne
    by_contra hne; exact hk1_ne (if_neg hne)
  have hk2 : xorOriginLaw.k₂ ω = constStrat1 (fin2ToBool (xorOriginLaw.u₂ ω)) := by
    simp only [xorOriginLaw, diracDist] at hk2_ne
    by_contra hne; exact hk2_ne (if_neg hne)
  have hstep_ne : (general.W (xorOriginLaw.k₁ ω 0 (fun j => xorOriginLaw.z₁ ω ⟨j.1, j.2.trans (0 : Fin 1).2⟩),
      xorOriginLaw.k₂ ω 0 (fun j => xorOriginLaw.z₂ ω ⟨j.1, j.2.trans (0 : Fin 1).2⟩),
      xorOriginLaw.s ω 0)).pmf (xorOriginLaw.y ω 0, xorOriginLaw.z₁ ω 0, xorOriginLaw.z₂ ω 0) ≠ 0 := by
    simp only [trajDist, Fin.prod_univ_one, stepPmf] at htr_ne
    exact right_ne_zero_of_mul htr_ne
  rw [hk1, hk2] at hstep_ne
  simp only [constStrat1, general, diracDist] at hstep_ne
  have hstep : (xorOriginLaw.y ω 0, xorOriginLaw.z₁ ω 0, xorOriginLaw.z₂ ω 0) =
      (output (fin2ToBool (xorOriginLaw.u₁ ω), fin2ToBool (xorOriginLaw.u₂ ω)),
       ((xorOriginLaw.s ω 0).1, fin2ToBool (xorOriginLaw.u₂ ω)),
       ((xorOriginLaw.s ω 0).2, fin2ToBool (xorOriginLaw.u₁ ω))) := by
    by_contra hne; exact hstep_ne (if_neg hne)
  have hy : xorOriginLaw.y ω 0 = output (fin2ToBool (xorOriginLaw.u₁ ω), fin2ToBool (xorOriginLaw.u₂ ω)) :=
    (Prod.mk.inj hstep).1
  have hz1 : xorOriginLaw.z₁ ω 0 = ((xorOriginLaw.s ω 0).1, fin2ToBool (xorOriginLaw.u₂ ω)) :=
    (Prod.mk.inj (Prod.mk.inj hstep).2).1
  have hz2 : xorOriginLaw.z₂ ω 0 = ((xorOriginLaw.s ω 0).2, fin2ToBool (xorOriginLaw.u₁ ω)) :=
    (Prod.mk.inj (Prod.mk.inj hstep).2).2
  have hv1 : (xorOriginLaw.v₁c ω, xorOriginLaw.v₁p ω) = (boolToFin2 (xorOriginLaw.z₁ ω 0).1, (0 : Fin 1)) := by
    simp only [xorOriginLaw, diracDist] at hv1_ne
    by_contra hne; exact hv1_ne (if_neg hne)
  have hv2 : (xorOriginLaw.v₂c ω, xorOriginLaw.v₂p ω) = (boolToFin2 (xorOriginLaw.z₂ ω 0).1, (0 : Fin 1)) := by
    simp only [xorOriginLaw, diracDist] at hv2_ne
    by_contra hne; exact hv2_ne (if_neg hne)
  rw [hz1] at hv1
  rw [hz2] at hv2
  exact ⟨hk1, hk2, hy, hz1, hz2, (Prod.mk.inj hv1).1, (Prod.mk.inj hv2).1⟩

private theorem origin_map_u_s :
    xorOriginLaw.joint.map originProj = (fair.prod fair).prod (fair.prod fair) := by
  apply probDist_eq_of_pmf; rintro ⟨⟨x1, x2⟩, ⟨a1, a2⟩⟩
  let u0 : Fin xorOriginLaw.nU := (0 : Fin 1)
  let u1' : Fin xorOriginLaw.nU₁ := boolToFin2 x1
  let u2' : Fin xorOriginLaw.nU₂ := boolToFin2 x2
  let k1' : Strat general.Z₁ general.X₁ 1 := constStrat1 x1
  let k2' : Strat general.Z₂ general.X₂ 1 := constStrat1 x2
  let t' : Traj general 1 :=
    (fun _ => (a1, a2), fun _ => output (x1, x2), fun _ => (a1, x2), fun _ => (a2, x1))
  let v1' : Fin xorOriginLaw.nV₁c × Fin xorOriginLaw.nV₁p := (boolToFin2 a1, (0 : Fin 1))
  let v2' : Fin xorOriginLaw.nV₂c × Fin xorOriginLaw.nV₂p := (boolToFin2 a2, (0 : Fin 1))
  let ω' : xorOriginLaw.Sample := (u0, u1', u2', k1', k2', t', v1', v2')
  simp only [ProbDist.map]
  rw [Finset.sum_eq_single ω']
  · have hcond : originProj ω' = ((x1, x2), (a1, a2)) := by
      simp [originProj, ω', u1', u2', t', LlloyLaw.u₁, LlloyLaw.u₂, LlloyLaw.s, LlloyLaw.traj,
        fin2ToBool_boolToFin2]
    rw [if_pos hcond]
    simp only [LlloyLaw.joint, xorOriginLaw, ω', u0, u1', u2', k1', k2', t', v1', v2',
      LlloyLaw.u, LlloyLaw.u₁, LlloyLaw.u₂, LlloyLaw.k₁, LlloyLaw.k₂, LlloyLaw.traj,
      LlloyLaw.s, LlloyLaw.y, LlloyLaw.z₁, LlloyLaw.z₂, LlloyLaw.v₁c, LlloyLaw.v₁p,
      LlloyLaw.v₂c, LlloyLaw.v₂p, fin2ToBool_boolToFin2, general, diracDist,
      trajDist, stepPmf, Fin.prod_univ_one, constStrat1, ProbDist.uniform, ProbDist.prod,
      fair, ProbDist.bernoulli, Fintype.card_fin]
    cases x1 <;> cases x2 <;> cases a1 <;> cases a2 <;> norm_num
  · intro ω _ hne
    by_cases hp : xorOriginLaw.joint.pmf ω = 0
    · simp [hp]
    · by_cases hc : originProj ω = ((x1, x2), (a1, a2))
      · exfalso; apply hne
        obtain ⟨hk1, hk2, hy, hz1, hz2, hv1, hv2⟩ := origin_pmf_pos hp
        have hx1 : fin2ToBool (xorOriginLaw.u₁ ω) = x1 := (Prod.mk.inj (Prod.mk.inj hc).1).1
        have hx2 : fin2ToBool (xorOriginLaw.u₂ ω) = x2 := (Prod.mk.inj (Prod.mk.inj hc).1).2
        have hs : xorOriginLaw.s ω 0 = (a1, a2) := (Prod.mk.inj hc).2
        have : Subsingleton (Fin xorOriginLaw.nU) := by dsimp [xorOriginLaw]; infer_instance
        have : Subsingleton (Fin xorOriginLaw.nV₁p) := by dsimp [xorOriginLaw]; infer_instance
        have : Subsingleton (Fin xorOriginLaw.nV₂p) := by dsimp [xorOriginLaw]; infer_instance
        have hu1 : xorOriginLaw.u₁ ω = u1' := by
          have := boolToFin2_fin2ToBool (xorOriginLaw.u₁ ω); rw [hx1] at this; exact this.symm
        have hu2 : xorOriginLaw.u₂ ω = u2' := by
          have := boolToFin2_fin2ToBool (xorOriginLaw.u₂ ω); rw [hx2] at this; exact this.symm
        have ht : xorOriginLaw.traj ω = t' := by
          refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
          · funext i; fin_cases i; exact hs
          · funext i; fin_cases i; exact hy.trans (by rw [hx1, hx2])
          · funext i; fin_cases i; exact hz1.trans (by rw [hs, hx2])
          · funext i; fin_cases i; exact hz2.trans (by rw [hs, hx1])
        have hk1' : xorOriginLaw.k₁ ω = k1' := hk1.trans (by rw [hx1])
        have hk2' : xorOriginLaw.k₂ ω = k2' := hk2.trans (by rw [hx2])
        have hv1' : xorOriginLaw.v₁c ω = v1'.1 := hv1.trans (by rw [hs])
        have hv2' : xorOriginLaw.v₂c ω = v2'.1 := hv2.trans (by rw [hs])
        exact Prod.ext (Subsingleton.elim _ _) (Prod.ext hu1 (Prod.ext hu2
          (Prod.ext hk1' (Prod.ext hk2' (Prod.ext ht
            (Prod.ext (Prod.ext hv1' (Subsingleton.elim _ _))
              (Prod.ext hv2' (Subsingleton.elim _ _))))))))
      · simp [hc]
  · intro h; exact absurd (mem_univ ω') h

private theorem origin_map_eq_push {α : Type} [Fintype α]
    (f : xorOriginLaw.Sample → α) (g : Pair × Pair → α)
    (hfg : ∀ ω, xorOriginLaw.joint.pmf ω ≠ 0 → f ω = g (originProj ω)) :
    xorOriginLaw.joint.map f = ((fair.prod fair).prod (fair.prod fair)).map g := by
  rw [← origin_map_u_s, EntropyChain.map_comp]
  apply probDist_eq_of_pmf; intro a
  simp only [ProbDist.map, Function.comp_apply]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hp : xorOriginLaw.joint.pmf ω = 0
  · simp [hp]
  · simp only [hfg ω hp]

private theorem origin_H_push {α β : Type} [Fintype α] [Fintype β]
    (f : xorOriginLaw.Sample → α) (g : Pair × Pair → β) (e : α → β)
    (he : Function.Injective e)
    (hfg : ∀ ω, xorOriginLaw.joint.pmf ω ≠ 0 → e (f ω) = g (originProj ω)) :
    shannonEntropy (xorOriginLaw.joint.map f) =
    shannonEntropy (((fair.prod fair).prod (fair.prod fair)).map g) := by
  rw [← shannonEntropy_map_inj _ he, EntropyChain.map_comp]
  exact congrArg shannonEntropy (origin_map_eq_push (e ∘ f) g hfg)

private theorem cmi_subsingleton_left' {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [Subsingleton α] (P : ProbDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    cmi P X Y Z = 0 := by
  by_cases h : Nonempty Ω
  · obtain ⟨ω₀⟩ := h
    have hX : X = fun _ => X ω₀ := funext fun ω => Subsingleton.elim (X ω) (X ω₀)
    rw [hX, cmi_const_left]
  · exfalso; have : IsEmpty Ω := not_nonempty_iff.mp h; have h1 := P.sum_one; simp at h1

private theorem cmi_zero_of_det_left {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (φ : γ → α)
    (hdet : ∀ ω, P.pmf ω ≠ 0 → X ω = φ (Z ω)) :
    cmi P X Y Z = 0 := by
  rw [cmi_unfold]
  have h1 : P.map (fun ω => (X ω, Z ω)) = (P.map Z).map (fun z => (φ z, z)) := by
    rw [map_comp]
    apply probDist_eq_of_pmf; intro a
    simp only [ProbDist.map, Function.comp_apply]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hp : P.pmf ω = 0
    · simp [hp]
    · by_cases heq : (φ (Z ω), Z ω) = a <;> simp [hdet ω hp, heq]
  have h2 : P.map (fun ω => (X ω, Y ω, Z ω)) =
      (P.map (fun ω => (Y ω, Z ω))).map (fun yz => (φ yz.2, yz.1, yz.2)) := by
    rw [map_comp]
    apply probDist_eq_of_pmf; intro a
    simp only [ProbDist.map, Function.comp_apply]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hp : P.pmf ω = 0
    · simp [hp]
    · by_cases heq : (φ (Z ω), Y ω, Z ω) = a <;> simp [hdet ω hp, heq]
  rw [h1, shannonEntropy_map_inj _ (fun _ _ h => (Prod.mk.inj h).2),
      h2, shannonEntropy_map_inj _ (fun _ _ h => (Prod.mk.inj h).2)]
  ring

private theorem tests_eq_of_fields' {a b : Tests}
    (h1 : a.crib₁ = b.crib₁) (h2 : a.crib₂ = b.crib₂)
    (h3 : a.own₁ = b.own₁) (h4 : a.own₂ = b.own₂)
    (h5 : a.both = b.both) (h6 : a.outputRoom = b.outputRoom)
    (h7 : a.loss₁ = b.loss₁) (h8 : a.loss₂ = b.loss₂) : a = b := by
  cases a; cases b; simp only at h1 h2 h3 h4 h5 h6 h7 h8; simp [h1, h2, h3, h4, h5, h6, h7, h8]

private theorem log2_eight : log2 8 = 3 := by
  unfold log2
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos h2)
  rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
  field_simp [hlog]; norm_num

private theorem log2_four : log2 4 = 2 := by
  unfold log2
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos h2)
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
  field_simp [hlog]; norm_num

theorem xorOriginLaw_tests_eq :
    xorOriginLaw.tests = echoTests exposeBit exposeBit readBit readBit := by
  have : Subsingleton (Fin xorOriginLaw.nU) := by dsimp [xorOriginLaw]; infer_instance
  have : Subsingleton (Fin xorOriginLaw.nV₁p) := by dsimp [xorOriginLaw]; infer_instance
  have : Subsingleton (Fin xorOriginLaw.nV₂p) := by dsimp [xorOriginLaw]; infer_instance
  let P4 := (fair.prod fair).prod (fair.prod fair)
  have hH4 : shannonEntropy P4 = 4 := by
    simp [P4, Bridge.shannonEntropy_prod, fair_entropy]; norm_num
  have hP4_unif : P4 = ProbDist.uniform := by
    apply probDist_eq_of_pmf; rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp [P4, ProbDist.prod, fair, ProbDist.bernoulli, ProbDist.uniform]; norm_num
  have hP4_fst : P4.map Prod.fst = fair.prod fair := by
    apply probDist_eq_of_pmf; intro x
    simp only [ProbDist.map, P4]
    rw [Fintype.sum_prod_type (α₁ := Pair), Finset.sum_eq_single x]
    · simp only [↓reduceIte]
      have : ∀ s : Pair, ((fair.prod fair).prod (fair.prod fair)).pmf (x, s) =
          (fair.prod fair).pmf x * (fair.prod fair).pmf s := fun _ => rfl
      simp_rw [this, ← mul_sum, ProbDist.sum_one, mul_one]
    · intro x' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (mem_univ x) h
  have hP4_x1 : P4.map (fun t => t.1.1) = fair := by
    have : (fun t : Pair × Pair => t.1.1) = Prod.fst ∘ Prod.fst := rfl
    rw [this, ← map_comp, hP4_fst, fair_project Prod.fst (.inl rfl)]
  have hP4_x2 : P4.map (fun t => t.1.2) = fair := by
    have : (fun t : Pair × Pair => t.1.2) = Prod.snd ∘ Prod.fst := rfl
    rw [this, ← map_comp, hP4_fst, fair_project Prod.snd (.inr (.inl rfl))]
  have hH3 : ∀ (g : Pair × Pair → Bool × Bool × Bool),
      (∃ e : Pair × Pair ≃ (Bool × Bool × Bool) × Bool, ∀ t, g t = (e t).1) →
      shannonEntropy (P4.map g) = 3 := by
    intro g ⟨e, he⟩
    have hmap : P4.map g = ProbDist.uniform := by
      rw [hP4_unif]
      apply probDist_eq_of_pmf; intro y
      simp only [ProbDist.map, ProbDist.uniform]
      rw [Fintype.sum_equiv e _ (fun p => if p.1 = y then (1 / (Fintype.card (Pair × Pair) : ℝ)) else 0)
        (fun t => by simp [he t])]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
      · simp; norm_num
      · intro y' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (mem_univ y) h
    rw [hmap, Known.shannonEntropy_uniform]
    have hc : (Fintype.card (Bool × Bool × Bool) : ℝ) = 8 := by norm_num
    rw [hc, log2_eight]
  have hH2 : ∀ (g : Pair × Pair → Bool × Bool),
      (∃ e : Pair × Pair ≃ (Bool × Bool) × (Bool × Bool), ∀ t, g t = (e t).1) →
      shannonEntropy (P4.map g) = 2 := by
    intro g ⟨e, he⟩
    have hmap : P4.map g = ProbDist.uniform := by
      rw [hP4_unif]
      apply probDist_eq_of_pmf; intro y
      simp only [ProbDist.map, ProbDist.uniform]
      rw [Fintype.sum_equiv e _ (fun p => if p.1 = y then (1 / (Fintype.card (Pair × Pair) : ℝ)) else 0)
        (fun t => by simp [he t])]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
      · simp; norm_num
      · intro y' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (mem_univ y) h
    rw [hmap, Known.shannonEntropy_uniform]
    have hc : (Fintype.card (Bool × Bool) : ℝ) = 4 := by norm_num
    rw [hc, log2_four]
  have he_crib1 : (echoTests exposeBit exposeBit readBit readBit).crib₁ = 0 := by
    have hg := fair_project Prod.snd (.inr (.inl rfl))
    simp [echoTests, leftRoom, hg, Bridge.shannonEntropy_prod, fair_entropy, exposed_info]
  have he_crib2 : (echoTests exposeBit exposeBit readBit readBit).crib₂ = 0 := by
    have hf := fair_project Prod.fst (.inl rfl)
    simp [echoTests, rightRoom, hf, Bridge.shannonEntropy_prod, fair_entropy, exposed_info]
  have he_out : (echoTests exposeBit exposeBit readBit readBit).outputRoom = 1 := by
    have hu := fair_project output (.inr (.inr rfl))
    simp [echoTests, hu, fair_entropy]
  -- 1. crib₁ = 0: I(U₁; Z₂ | U, U₂, K₂) = 1 and I(V₁c; K₁, Z₁ | F₀, K₂, Z₂) = 1
  have hcrib1 : xorOriginLaw.tests.crib₁ = 0 := by
    dsimp only [LlloyLaw.tests]
    have h1 : cmi xorOriginLaw.joint xorOriginLaw.u₁ xorOriginLaw.z₂
        (fun ω => (xorOriginLaw.u ω, xorOriginLaw.u₂ ω, xorOriginLaw.k₂ ω)) = 1 := by
      rw [cmi_unfold]
      have hA : shannonEntropy (xorOriginLaw.joint.map (fun ω => (xorOriginLaw.u₁ ω, xorOriginLaw.u ω, xorOriginLaw.u₂ ω, xorOriginLaw.k₂ ω))) = 2 := by
        rw [origin_H_push _ (fun t => (t.1.1, t.1.2, t.1.2))
          (fun p => (fin2ToBool p.1, fin2ToBool p.2.2.1, (strat1ToBool p.2.2.2 : Bool)))
          (by rintro ⟨a1, u1, b1, k1⟩ ⟨a2, u2, b2, k2⟩ h; dsimp only at h; simp only [Prod.mk.injEq] at h
              exact Prod.ext (fin2ToBool_inj h.1) (Prod.ext (Subsingleton.elim _ _) (Prod.ext (fin2ToBool_inj h.2.1) (strat1ToBool_inj h.2.2))))
          (fun ω hp => by simp [(origin_pmf_pos hp).2.1]; rfl)]
        rw [show (fun t : Pair × Pair => (t.1.1, t.1.2, t.1.2)) =
          (fun x : Pair => (x.1, x.2, x.2)) ∘ Prod.fst from rfl,
          shannonEntropy_map_comp_inj P4 (X := Prod.fst) (f := fun x : Pair => (x.1, x.2, x.2))
            (fun a b h => by dsimp only at h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1),
          hP4_fst, Bridge.shannonEntropy_prod, fair_entropy]; norm_num
      have hB : shannonEntropy (xorOriginLaw.joint.map (fun ω => (xorOriginLaw.z₂ ω, xorOriginLaw.u ω, xorOriginLaw.u₂ ω, xorOriginLaw.k₂ ω))) = 3 := by
        rw [origin_H_push _ (fun t => (t.2.2, t.1.1, t.1.2, t.1.2))
          (fun p => ((p.1 0).1, (p.1 0).2, fin2ToBool p.2.2.1, (strat1ToBool p.2.2.2 : Bool)))
          (by rintro ⟨z1, u1, b1, k1⟩ ⟨z2, u2, b2, k2⟩ h; dsimp only at h; simp only [Prod.mk.injEq] at h
              refine Prod.ext ?_ (Prod.ext (Subsingleton.elim _ _) (Prod.ext (fin2ToBool_inj h.2.2.1) (strat1ToBool_inj h.2.2.2)))
              funext i; fin_cases i; exact Prod.ext h.1 h.2.1)
          (fun ω hp => by obtain ⟨_, hk2, _, _, hz2, _, _⟩ := origin_pmf_pos hp; simp [hk2, hz2]; rfl)]
        rw [show (fun t : Pair × Pair => (t.2.2, t.1.1, t.1.2, t.1.2)) =
          (fun r : Bool × Bool × Bool => (r.1, r.2.1, r.2.2, r.2.2)) ∘
          (fun t : Pair × Pair => (t.2.2, t.1.1, t.1.2)) from rfl,
          shannonEntropy_map_comp_inj P4 (X := fun t : Pair × Pair => (t.2.2, t.1.1, t.1.2))
            (f := fun r : Bool × Bool × Bool => (r.1, r.2.1, r.2.2, r.2.2))
            (fun a b h => by dsimp only at h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2.1))]
        exact hH3 _ ⟨⟨fun t => ((t.2.2, t.1.1, t.1.2), t.2.1),
          fun p => ((p.1.2.1, p.1.2.2), (p.2, p.1.1)), fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩
      have hC : shannonEntropy (xorOriginLaw.joint.map (fun ω => (xorOriginLaw.u₁ ω, xorOriginLaw.z₂ ω, xorOriginLaw.u ω, xorOriginLaw.u₂ ω, xorOriginLaw.k₂ ω))) = 3 := by
        rw [origin_H_push _ (fun t => (t.1.1, t.2.2, t.1.1, t.1.2, t.1.2))
          (fun p => (fin2ToBool p.1, (p.2.1 0).1, (p.2.1 0).2, fin2ToBool p.2.2.2.1, (strat1ToBool p.2.2.2.2 : Bool)))
          (by rintro ⟨a1, z1, u1, b1, k1⟩ ⟨a2, z2, u2, b2, k2⟩ h; dsimp only at h; simp only [Prod.mk.injEq] at h
              refine Prod.ext (fin2ToBool_inj h.1) (Prod.ext ?_ (Prod.ext (Subsingleton.elim _ _) (Prod.ext (fin2ToBool_inj h.2.2.2.1) (strat1ToBool_inj h.2.2.2.2))))
              funext i; fin_cases i; exact Prod.ext h.2.1 h.2.2.1)
          (fun ω hp => by obtain ⟨_, hk2, _, _, hz2, _, _⟩ := origin_pmf_pos hp; simp [hk2, hz2]; rfl)]
        rw [show (fun t : Pair × Pair => (t.1.1, t.2.2, t.1.1, t.1.2, t.1.2)) =
          (fun r : Bool × Bool × Bool => (r.2.1, r.1, r.2.1, r.2.2, r.2.2)) ∘
          (fun t : Pair × Pair => (t.2.2, t.1.1, t.1.2)) from rfl,
          shannonEntropy_map_comp_inj P4 (X := fun t : Pair × Pair => (t.2.2, t.1.1, t.1.2))
            (f := fun r : Bool × Bool × Bool => (r.2.1, r.1, r.2.1, r.2.2, r.2.2))
            (fun a b h => by dsimp only at h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2.2.1))]
        exact hH3 _ ⟨⟨fun t => ((t.2.2, t.1.1, t.1.2), t.2.1),
          fun p => ((p.1.2.1, p.1.2.2), (p.2, p.1.1)), fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩
      have hD : shannonEntropy (xorOriginLaw.joint.map (fun ω => (xorOriginLaw.u ω, xorOriginLaw.u₂ ω, xorOriginLaw.k₂ ω))) = 1 := by
        rw [origin_H_push _ (fun t => (t.1.2, t.1.2))
          (fun p => (fin2ToBool p.2.1, (strat1ToBool p.2.2 : Bool)))
          (by rintro ⟨u1, b1, k1⟩ ⟨u2, b2, k2⟩ h; dsimp only at h; simp only [Prod.mk.injEq] at h
              exact Prod.ext (Subsingleton.elim _ _) (Prod.ext (fin2ToBool_inj h.1) (strat1ToBool_inj h.2)))
          (fun ω hp => by simp [(origin_pmf_pos hp).2.1]; rfl)]
        rw [show (fun t : Pair × Pair => (t.1.2, t.1.2)) =
          (fun b : Bool => (b, b)) ∘ (fun t : Pair × Pair => t.1.2) from rfl,
          shannonEntropy_map_comp_inj P4 (X := fun t : Pair × Pair => t.1.2) (f := fun b : Bool => (b, b))
            (fun _ _ h => (Prod.mk.inj h).1), hP4_x2, fair_entropy]
      rw [hA, hB, hC, hD]; norm_num
    have h2 : cmi xorOriginLaw.joint xorOriginLaw.v₁c (fun ω => (xorOriginLaw.k₁ ω, xorOriginLaw.z₁ ω))
        (fun ω => (xorOriginLaw.f₀ ω, xorOriginLaw.k₂ ω, xorOriginLaw.z₂ ω)) = 1 := by
      rw [cmi_unfold]
      have hA : shannonEntropy (xorOriginLaw.joint.map (fun ω => (xorOriginLaw.v₁c ω, xorOriginLaw.f₀ ω, xorOriginLaw.k₂ ω, xorOriginLaw.z₂ ω))) = 4 := by
        rw [origin_H_push _ (fun t => (t.2.1, t.1.1, t.1.2, t.1.2, t.2.2, t.1.1))
          (fun p => (fin2ToBool p.1, fin2ToBool p.2.1.2.1, fin2ToBool p.2.1.2.2, (strat1ToBool p.2.2.1 : Bool), (p.2.2.2 0).1, (p.2.2.2 0).2))
          (by rintro ⟨v1, ⟨u1, a1, b1⟩, k1, z1⟩ ⟨v2, ⟨u2, a2, b2⟩, k2, z2⟩ h; dsimp only at h; simp only [Prod.mk.injEq] at h
              refine Prod.ext (fin2ToBool_inj h.1) (Prod.ext (Prod.ext (Subsingleton.elim _ _)
                (Prod.ext (fin2ToBool_inj h.2.1) (fin2ToBool_inj h.2.2.1))) (Prod.ext (strat1ToBool_inj h.2.2.2.1) ?_))
              funext i; fin_cases i; exact Prod.ext h.2.2.2.2.1 h.2.2.2.2.2)
          (fun ω hp => by obtain ⟨_, hk2, _, _, hz2, hv1, _⟩ := origin_pmf_pos hp
                          simp [LlloyLaw.f₀, hk2, hz2, hv1, fin2ToBool_boolToFin2]; rfl)]
        rw [shannonEntropy_map_inj P4 (by
          rintro ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩ ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩ h; dsimp only at h; simp only [Prod.mk.injEq] at h
          exact Prod.ext (Prod.ext h.2.1 h.2.2.1) (Prod.ext h.1 h.2.2.2.2.1)), hH4]
      have hB : shannonEntropy (xorOriginLaw.joint.map (fun ω => ((xorOriginLaw.k₁ ω, xorOriginLaw.z₁ ω), xorOriginLaw.f₀ ω, xorOriginLaw.k₂ ω, xorOriginLaw.z₂ ω))) = 4 := by
        rw [origin_H_push _ (fun t => (t.1.1, t.2.1, t.1.2, t.1.1, t.1.2, t.1.2, t.2.2, t.1.1))
          (fun p => ((strat1ToBool p.1.1 : Bool), (p.1.2 0).1, (p.1.2 0).2, fin2ToBool p.2.1.2.1, fin2ToBool p.2.1.2.2, (strat1ToBool p.2.2.1 : Bool), (p.2.2.2 0).1, (p.2.2.2 0).2))
          (by rintro ⟨⟨k1a, z1a⟩, ⟨u1, a1, b1⟩, k2a, z2a⟩ ⟨⟨k1b, z1b⟩, ⟨u2, a2, b2⟩, k2b, z2b⟩ h; dsimp only at h; simp only [Prod.mk.injEq] at h
              refine Prod.ext (Prod.ext (strat1ToBool_inj h.1) ?_) (Prod.ext (Prod.ext (Subsingleton.elim _ _)
                (Prod.ext (fin2ToBool_inj h.2.2.2.1) (fin2ToBool_inj h.2.2.2.2.1))) (Prod.ext (strat1ToBool_inj h.2.2.2.2.2.1) ?_))
              · funext i; fin_cases i; exact Prod.ext h.2.1 h.2.2.1
              · funext i; fin_cases i; exact Prod.ext h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2)
          (fun ω hp => by obtain ⟨hk1, hk2, _, hz1, hz2, _, _⟩ := origin_pmf_pos hp; simp [LlloyLaw.f₀, hk1, hk2, hz1, hz2]; exact ⟨rfl, rfl⟩)]
        rw [shannonEntropy_map_inj P4 (by
          rintro ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩ ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩ h; dsimp only at h; simp only [Prod.mk.injEq] at h
          exact Prod.ext (Prod.ext h.2.2.2.1 h.2.2.1) (Prod.ext h.2.1 h.2.2.2.2.2.2.1)), hH4]
      have hC : shannonEntropy (xorOriginLaw.joint.map (fun ω => (xorOriginLaw.v₁c ω, (xorOriginLaw.k₁ ω, xorOriginLaw.z₁ ω), xorOriginLaw.f₀ ω, xorOriginLaw.k₂ ω, xorOriginLaw.z₂ ω))) = 4 := by
        rw [origin_H_push _ (fun t => (t.2.1, t.1.1, t.2.1, t.1.2, t.1.1, t.1.2, t.1.2, t.2.2, t.1.1))
          (fun p => (fin2ToBool p.1, (strat1ToBool p.2.1.1 : Bool), (p.2.1.2 0).1, (p.2.1.2 0).2, fin2ToBool p.2.2.1.2.1, fin2ToBool p.2.2.1.2.2, (strat1ToBool p.2.2.2.1 : Bool), (p.2.2.2.2 0).1, (p.2.2.2.2 0).2))
          (by rintro ⟨v1, ⟨k1a, z1a⟩, ⟨u1, a1, b1⟩, k2a, z2a⟩ ⟨v2, ⟨k1b, z1b⟩, ⟨u2, a2, b2⟩, k2b, z2b⟩ h; dsimp only at h; simp only [Prod.mk.injEq] at h
              refine Prod.ext (fin2ToBool_inj h.1) (Prod.ext (Prod.ext (strat1ToBool_inj h.2.1) ?_) (Prod.ext (Prod.ext (Subsingleton.elim _ _)
                (Prod.ext (fin2ToBool_inj h.2.2.2.2.1) (fin2ToBool_inj h.2.2.2.2.2.1))) (Prod.ext (strat1ToBool_inj h.2.2.2.2.2.2.1) ?_)))
              · funext i; fin_cases i; exact Prod.ext h.2.2.1 h.2.2.2.1
              · funext i; fin_cases i; exact Prod.ext h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2)
          (fun ω hp => by obtain ⟨hk1, hk2, _, hz1, hz2, hv1, _⟩ := origin_pmf_pos hp
                          simp [LlloyLaw.f₀, hk1, hk2, hz1, hz2, hv1, fin2ToBool_boolToFin2]; exact ⟨rfl, rfl⟩)]
        rw [shannonEntropy_map_inj P4 (by
          rintro ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩ ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩ h; dsimp only at h; simp only [Prod.mk.injEq] at h
          exact Prod.ext (Prod.ext h.2.2.2.2.1 h.2.2.2.1) (Prod.ext h.1 h.2.2.2.2.2.2.2.1)), hH4]
      have hD : shannonEntropy (xorOriginLaw.joint.map (fun ω => (xorOriginLaw.f₀ ω, xorOriginLaw.k₂ ω, xorOriginLaw.z₂ ω))) = 3 := by
        rw [origin_H_push _ (fun t => (t.1.1, t.1.2, t.1.2, t.2.2, t.1.1))
          (fun p => (fin2ToBool p.1.2.1, fin2ToBool p.1.2.2, (strat1ToBool p.2.1 : Bool), (p.2.2 0).1, (p.2.2 0).2))
          (by rintro ⟨⟨u1, a1, b1⟩, k2a, z2a⟩ ⟨⟨u2, a2, b2⟩, k2b, z2b⟩ h; dsimp only at h; simp only [Prod.mk.injEq] at h
              refine Prod.ext (Prod.ext (Subsingleton.elim _ _) (Prod.ext (fin2ToBool_inj h.1) (fin2ToBool_inj h.2.1)))
                (Prod.ext (strat1ToBool_inj h.2.2.1) ?_)
              funext i; fin_cases i; exact Prod.ext h.2.2.2.1 h.2.2.2.2)
          (fun ω hp => by obtain ⟨_, hk2, _, _, hz2, _, _⟩ := origin_pmf_pos hp; simp [LlloyLaw.f₀, hk2, hz2]; rfl)]
        rw [show (fun t : Pair × Pair => (t.1.1, t.1.2, t.1.2, t.2.2, t.1.1)) =
          (fun r : Bool × Bool × Bool => (r.1, r.2.1, r.2.1, r.2.2, r.1)) ∘
          (fun t : Pair × Pair => (t.1.1, t.1.2, t.2.2)) from rfl,
          shannonEntropy_map_comp_inj P4 (X := fun t : Pair × Pair => (t.1.1, t.1.2, t.2.2))
            (f := fun r : Bool × Bool × Bool => (r.1, r.2.1, r.2.1, r.2.2, r.1))
            (fun a b h => by dsimp only at h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2.2.1))]
        exact hH3 _ ⟨⟨fun t => ((t.1.1, t.1.2, t.2.2), t.2.1),
          fun p => ((p.1.1, p.1.2.1), (p.2, p.1.2.2)), fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩
      rw [hA, hB, hC, hD]; norm_num
    rw [h1, h2, sub_self]
  -- 2. crib₂ = 0 (symmetric)
  have hcrib2 : xorOriginLaw.tests.crib₂ = 0 := by
    dsimp only [LlloyLaw.tests]
    have h1 : cmi xorOriginLaw.joint xorOriginLaw.u₂ xorOriginLaw.z₁
        (fun ω => (xorOriginLaw.u ω, xorOriginLaw.u₁ ω, xorOriginLaw.k₁ ω)) = 1 := by
      rw [cmi_unfold]
      have hA : shannonEntropy (xorOriginLaw.joint.map (fun ω => (xorOriginLaw.u₂ ω, xorOriginLaw.u ω, xorOriginLaw.u₁ ω, xorOriginLaw.k₁ ω))) = 2 := by
        rw [origin_H_push _ (fun t => (t.1.2, t.1.1, t.1.1))
          (fun p => (fin2ToBool p.1, fin2ToBool p.2.2.1, (strat1ToBool p.2.2.2 : Bool)))
          (by rintro ⟨a1, u1, b1, k1⟩ ⟨a2, u2, b2, k2⟩ h; dsimp only at h; simp only [Prod.mk.injEq] at h
              exact Prod.ext (fin2ToBool_inj h.1) (Prod.ext (Subsingleton.elim _ _) (Prod.ext (fin2ToBool_inj h.2.1) (strat1ToBool_inj h.2.2))))
          (fun ω hp => by simp [(origin_pmf_pos hp).1]; rfl)]
        rw [show (fun t : Pair × Pair => (t.1.2, t.1.1, t.1.1)) =
          (fun x : Pair => (x.2, x.1, x.1)) ∘ Prod.fst from rfl,
          shannonEntropy_map_comp_inj P4 (X := Prod.fst) (f := fun x : Pair => (x.2, x.1, x.1))
            (fun a b h => by dsimp only at h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 h.1),
          hP4_fst, Bridge.shannonEntropy_prod, fair_entropy]; norm_num
      have hB : shannonEntropy (xorOriginLaw.joint.map (fun ω => (xorOriginLaw.z₁ ω, xorOriginLaw.u ω, xorOriginLaw.u₁ ω, xorOriginLaw.k₁ ω))) = 3 := by
        rw [origin_H_push _ (fun t => (t.2.1, t.1.2, t.1.1, t.1.1))
          (fun p => ((p.1 0).1, (p.1 0).2, fin2ToBool p.2.2.1, (strat1ToBool p.2.2.2 : Bool)))
          (by rintro ⟨z1, u1, b1, k1⟩ ⟨z2, u2, b2, k2⟩ h; dsimp only at h; simp only [Prod.mk.injEq] at h
              refine Prod.ext ?_ (Prod.ext (Subsingleton.elim _ _) (Prod.ext (fin2ToBool_inj h.2.2.1) (strat1ToBool_inj h.2.2.2)))
              funext i; fin_cases i; exact Prod.ext h.1 h.2.1)
          (fun ω hp => by obtain ⟨hk1, _, _, hz1, _, _, _⟩ := origin_pmf_pos hp; simp [hk1, hz1]; rfl)]
        rw [show (fun t : Pair × Pair => (t.2.1, t.1.2, t.1.1, t.1.1)) =
          (fun r : Bool × Bool × Bool => (r.1, r.2.1, r.2.2, r.2.2)) ∘
          (fun t : Pair × Pair => (t.2.1, t.1.2, t.1.1)) from rfl,
          shannonEntropy_map_comp_inj P4 (X := fun t : Pair × Pair => (t.2.1, t.1.2, t.1.1))
            (f := fun r : Bool × Bool × Bool => (r.1, r.2.1, r.2.2, r.2.2))
            (fun a b h => by dsimp only at h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2.1))]
        exact hH3 _ ⟨⟨fun t => ((t.2.1, t.1.2, t.1.1), t.2.2),
          fun p => ((p.1.2.2, p.1.2.1), (p.1.1, p.2)), fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩
      have hC : shannonEntropy (xorOriginLaw.joint.map (fun ω => (xorOriginLaw.u₂ ω, xorOriginLaw.z₁ ω, xorOriginLaw.u ω, xorOriginLaw.u₁ ω, xorOriginLaw.k₁ ω))) = 3 := by
        rw [origin_H_push _ (fun t => (t.1.2, t.2.1, t.1.2, t.1.1, t.1.1))
          (fun p => (fin2ToBool p.1, (p.2.1 0).1, (p.2.1 0).2, fin2ToBool p.2.2.2.1, (strat1ToBool p.2.2.2.2 : Bool)))
          (by rintro ⟨a1, z1, u1, b1, k1⟩ ⟨a2, z2, u2, b2, k2⟩ h; dsimp only at h; simp only [Prod.mk.injEq] at h
              refine Prod.ext (fin2ToBool_inj h.1) (Prod.ext ?_ (Prod.ext (Subsingleton.elim _ _) (Prod.ext (fin2ToBool_inj h.2.2.2.1) (strat1ToBool_inj h.2.2.2.2))))
              funext i; fin_cases i; exact Prod.ext h.2.1 h.2.2.1)
          (fun ω hp => by obtain ⟨hk1, _, _, hz1, _, _, _⟩ := origin_pmf_pos hp; simp [hk1, hz1]; rfl)]
        rw [show (fun t : Pair × Pair => (t.1.2, t.2.1, t.1.2, t.1.1, t.1.1)) =
          (fun r : Bool × Bool × Bool => (r.2.1, r.1, r.2.1, r.2.2, r.2.2)) ∘
          (fun t : Pair × Pair => (t.2.1, t.1.2, t.1.1)) from rfl,
          shannonEntropy_map_comp_inj P4 (X := fun t : Pair × Pair => (t.2.1, t.1.2, t.1.1))
            (f := fun r : Bool × Bool × Bool => (r.2.1, r.1, r.2.1, r.2.2, r.2.2))
            (fun a b h => by dsimp only at h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2.2.1))]
        exact hH3 _ ⟨⟨fun t => ((t.2.1, t.1.2, t.1.1), t.2.2),
          fun p => ((p.1.2.2, p.1.2.1), (p.1.1, p.2)), fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩
      have hD : shannonEntropy (xorOriginLaw.joint.map (fun ω => (xorOriginLaw.u ω, xorOriginLaw.u₁ ω, xorOriginLaw.k₁ ω))) = 1 := by
        rw [origin_H_push _ (fun t => (t.1.1, t.1.1))
          (fun p => (fin2ToBool p.2.1, (strat1ToBool p.2.2 : Bool)))
          (by rintro ⟨u1, b1, k1⟩ ⟨u2, b2, k2⟩ h; dsimp only at h; simp only [Prod.mk.injEq] at h
              exact Prod.ext (Subsingleton.elim _ _) (Prod.ext (fin2ToBool_inj h.1) (strat1ToBool_inj h.2)))
          (fun ω hp => by simp [(origin_pmf_pos hp).1]; rfl)]
        rw [show (fun t : Pair × Pair => (t.1.1, t.1.1)) =
          (fun b : Bool => (b, b)) ∘ (fun t : Pair × Pair => t.1.1) from rfl,
          shannonEntropy_map_comp_inj P4 (X := fun t : Pair × Pair => t.1.1) (f := fun b : Bool => (b, b))
            (fun _ _ h => (Prod.mk.inj h).1), hP4_x1, fair_entropy]
      rw [hA, hB, hC, hD]; norm_num
    have h2 : cmi xorOriginLaw.joint xorOriginLaw.v₂c (fun ω => (xorOriginLaw.k₂ ω, xorOriginLaw.z₂ ω))
        (fun ω => (xorOriginLaw.f₀ ω, xorOriginLaw.k₁ ω, xorOriginLaw.z₁ ω)) = 1 := by
      rw [cmi_unfold]
      have hA : shannonEntropy (xorOriginLaw.joint.map (fun ω => (xorOriginLaw.v₂c ω, xorOriginLaw.f₀ ω, xorOriginLaw.k₁ ω, xorOriginLaw.z₁ ω))) = 4 := by
        rw [origin_H_push _ (fun t => (t.2.2, t.1.1, t.1.2, t.1.1, t.2.1, t.1.2))
          (fun p => (fin2ToBool p.1, fin2ToBool p.2.1.2.1, fin2ToBool p.2.1.2.2, (strat1ToBool p.2.2.1 : Bool), (p.2.2.2 0).1, (p.2.2.2 0).2))
          (by rintro ⟨v1, ⟨u1, a1, b1⟩, k1, z1⟩ ⟨v2, ⟨u2, a2, b2⟩, k2, z2⟩ h; dsimp only at h; simp only [Prod.mk.injEq] at h
              refine Prod.ext (fin2ToBool_inj h.1) (Prod.ext (Prod.ext (Subsingleton.elim _ _)
                (Prod.ext (fin2ToBool_inj h.2.1) (fin2ToBool_inj h.2.2.1))) (Prod.ext (strat1ToBool_inj h.2.2.2.1) ?_))
              funext i; fin_cases i; exact Prod.ext h.2.2.2.2.1 h.2.2.2.2.2)
          (fun ω hp => by obtain ⟨hk1, _, _, hz1, _, _, hv2⟩ := origin_pmf_pos hp
                          simp [LlloyLaw.f₀, hk1, hz1, hv2, fin2ToBool_boolToFin2]; rfl)]
        rw [shannonEntropy_map_inj P4 (by
          rintro ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩ ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩ h; dsimp only at h; simp only [Prod.mk.injEq] at h
          exact Prod.ext (Prod.ext h.2.1 h.2.2.1) (Prod.ext h.2.2.2.2.1 h.1)), hH4]
      have hB : shannonEntropy (xorOriginLaw.joint.map (fun ω => ((xorOriginLaw.k₂ ω, xorOriginLaw.z₂ ω), xorOriginLaw.f₀ ω, xorOriginLaw.k₁ ω, xorOriginLaw.z₁ ω))) = 4 := by
        rw [origin_H_push _ (fun t => (t.1.2, t.2.2, t.1.1, t.1.1, t.1.2, t.1.1, t.2.1, t.1.2))
          (fun p => ((strat1ToBool p.1.1 : Bool), (p.1.2 0).1, (p.1.2 0).2, fin2ToBool p.2.1.2.1, fin2ToBool p.2.1.2.2, (strat1ToBool p.2.2.1 : Bool), (p.2.2.2 0).1, (p.2.2.2 0).2))
          (by rintro ⟨⟨k2a, z2a⟩, ⟨u1, a1, b1⟩, k1a, z1a⟩ ⟨⟨k2b, z2b⟩, ⟨u2, a2, b2⟩, k1b, z1b⟩ h; dsimp only at h; simp only [Prod.mk.injEq] at h
              refine Prod.ext (Prod.ext (strat1ToBool_inj h.1) ?_) (Prod.ext (Prod.ext (Subsingleton.elim _ _)
                (Prod.ext (fin2ToBool_inj h.2.2.2.1) (fin2ToBool_inj h.2.2.2.2.1))) (Prod.ext (strat1ToBool_inj h.2.2.2.2.2.1) ?_))
              · funext i; fin_cases i; exact Prod.ext h.2.1 h.2.2.1
              · funext i; fin_cases i; exact Prod.ext h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2)
          (fun ω hp => by obtain ⟨hk1, hk2, _, hz1, hz2, _, _⟩ := origin_pmf_pos hp; simp [LlloyLaw.f₀, hk1, hk2, hz1, hz2]; exact ⟨rfl, rfl⟩)]
        rw [shannonEntropy_map_inj P4 (by
          rintro ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩ ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩ h; dsimp only at h; simp only [Prod.mk.injEq] at h
          exact Prod.ext (Prod.ext h.2.2.2.1 h.2.2.2.2.1) (Prod.ext h.2.2.2.2.2.2.1 h.2.1)), hH4]
      have hC : shannonEntropy (xorOriginLaw.joint.map (fun ω => (xorOriginLaw.v₂c ω, (xorOriginLaw.k₂ ω, xorOriginLaw.z₂ ω), xorOriginLaw.f₀ ω, xorOriginLaw.k₁ ω, xorOriginLaw.z₁ ω))) = 4 := by
        rw [origin_H_push _ (fun t => (t.2.2, t.1.2, t.2.2, t.1.1, t.1.1, t.1.2, t.1.1, t.2.1, t.1.2))
          (fun p => (fin2ToBool p.1, (strat1ToBool p.2.1.1 : Bool), (p.2.1.2 0).1, (p.2.1.2 0).2, fin2ToBool p.2.2.1.2.1, fin2ToBool p.2.2.1.2.2, (strat1ToBool p.2.2.2.1 : Bool), (p.2.2.2.2 0).1, (p.2.2.2.2 0).2))
          (by rintro ⟨v1, ⟨k2a, z2a⟩, ⟨u1, a1, b1⟩, k1a, z1a⟩ ⟨v2, ⟨k2b, z2b⟩, ⟨u2, a2, b2⟩, k1b, z1b⟩ h; dsimp only at h; simp only [Prod.mk.injEq] at h
              refine Prod.ext (fin2ToBool_inj h.1) (Prod.ext (Prod.ext (strat1ToBool_inj h.2.1) ?_) (Prod.ext (Prod.ext (Subsingleton.elim _ _)
                (Prod.ext (fin2ToBool_inj h.2.2.2.2.1) (fin2ToBool_inj h.2.2.2.2.2.1))) (Prod.ext (strat1ToBool_inj h.2.2.2.2.2.2.1) ?_)))
              · funext i; fin_cases i; exact Prod.ext h.2.2.1 h.2.2.2.1
              · funext i; fin_cases i; exact Prod.ext h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2)
          (fun ω hp => by obtain ⟨hk1, hk2, _, hz1, hz2, _, hv2⟩ := origin_pmf_pos hp
                          simp [LlloyLaw.f₀, hk1, hk2, hz1, hz2, hv2, fin2ToBool_boolToFin2]; exact ⟨rfl, rfl⟩)]
        rw [shannonEntropy_map_inj P4 (by
          rintro ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩ ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩ h; dsimp only at h; simp only [Prod.mk.injEq] at h
          exact Prod.ext (Prod.ext h.2.2.2.2.1 h.2.2.2.2.2.1) (Prod.ext h.2.2.2.2.2.2.2.1 h.1)), hH4]
      have hD : shannonEntropy (xorOriginLaw.joint.map (fun ω => (xorOriginLaw.f₀ ω, xorOriginLaw.k₁ ω, xorOriginLaw.z₁ ω))) = 3 := by
        rw [origin_H_push _ (fun t => (t.1.1, t.1.2, t.1.1, t.2.1, t.1.2))
          (fun p => (fin2ToBool p.1.2.1, fin2ToBool p.1.2.2, (strat1ToBool p.2.1 : Bool), (p.2.2 0).1, (p.2.2 0).2))
          (by rintro ⟨⟨u1, a1, b1⟩, k1a, z1a⟩ ⟨⟨u2, a2, b2⟩, k1b, z1b⟩ h; dsimp only at h; simp only [Prod.mk.injEq] at h
              refine Prod.ext (Prod.ext (Subsingleton.elim _ _) (Prod.ext (fin2ToBool_inj h.1) (fin2ToBool_inj h.2.1)))
                (Prod.ext (strat1ToBool_inj h.2.2.1) ?_)
              funext i; fin_cases i; exact Prod.ext h.2.2.2.1 h.2.2.2.2)
          (fun ω hp => by obtain ⟨hk1, _, _, hz1, _, _, _⟩ := origin_pmf_pos hp; simp [LlloyLaw.f₀, hk1, hz1]; rfl)]
        rw [show (fun t : Pair × Pair => (t.1.1, t.1.2, t.1.1, t.2.1, t.1.2)) =
          (fun r : Bool × Bool × Bool => (r.1, r.2.1, r.1, r.2.2, r.2.1)) ∘
          (fun t : Pair × Pair => (t.1.1, t.1.2, t.2.1)) from rfl,
          shannonEntropy_map_comp_inj P4 (X := fun t : Pair × Pair => (t.1.1, t.1.2, t.2.1))
            (f := fun r : Bool × Bool × Bool => (r.1, r.2.1, r.1, r.2.2, r.2.1))
            (fun a b h => by dsimp only at h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2.2.1))]
        exact hH3 _ ⟨⟨fun t => ((t.1.1, t.1.2, t.2.1), t.2.2),
          fun p => ((p.1.1, p.1.2.1), (p.1.2.2, p.2)), fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩
      rw [hA, hB, hC, hD]; norm_num
    rw [h1, h2, sub_self]
  -- 3-5. own₁ = own₂ = both = 0 since K₁, K₂ are deterministic in F₀ and V₁p, V₂p are Subsingleton
  have hown1 : xorOriginLaw.tests.own₁ = 0 := by
    dsimp only [LlloyLaw.tests]
    have h1 := cmi_zero_of_det_left xorOriginLaw.joint xorOriginLaw.k₁
      (fun ω => (xorOriginLaw.k₂ ω, xorOriginLaw.yCSI ω, xorOriginLaw.v₁c ω, xorOriginLaw.v₂c ω, xorOriginLaw.v₂p ω))
      xorOriginLaw.f₀ (fun f => constStrat1 (fin2ToBool f.2.1))
      (fun ω hp => (origin_pmf_pos hp).1)
    rw [h1, cmi_subsingleton_left' _ xorOriginLaw.v₁p, sub_zero]
  have hown2 : xorOriginLaw.tests.own₂ = 0 := by
    dsimp only [LlloyLaw.tests]
    have h1 := cmi_zero_of_det_left xorOriginLaw.joint xorOriginLaw.k₂
      (fun ω => (xorOriginLaw.k₁ ω, xorOriginLaw.yCSI ω, xorOriginLaw.v₁c ω, xorOriginLaw.v₂c ω, xorOriginLaw.v₁p ω))
      xorOriginLaw.f₀ (fun f => constStrat1 (fin2ToBool f.2.2))
      (fun ω hp => (origin_pmf_pos hp).2.1)
    rw [h1, cmi_subsingleton_left' _ xorOriginLaw.v₂p, sub_zero]
  have hboth : xorOriginLaw.tests.both = 0 := by
    dsimp only [LlloyLaw.tests]
    have h1 := cmi_zero_of_det_left xorOriginLaw.joint (fun ω => (xorOriginLaw.k₁ ω, xorOriginLaw.k₂ ω))
      (fun ω => (xorOriginLaw.yCSI ω, xorOriginLaw.v₁c ω, xorOriginLaw.v₂c ω))
      xorOriginLaw.f₀ (fun f => (constStrat1 (fin2ToBool f.2.1), constStrat1 (fin2ToBool f.2.2)))
      (fun ω hp => Prod.ext (origin_pmf_pos hp).1 (origin_pmf_pos hp).2.1)
    rw [h1, cmi_subsingleton_left' _ xorOriginLaw.v₁p, cmi_subsingleton_left' _ xorOriginLaw.v₂p, sub_zero, sub_zero]
  -- 6. outputRoom = 1: I(K₁, K₂; Y, S) = 1 and all 4 CMI terms vanish
  have hout : xorOriginLaw.tests.outputRoom = 1 := by
    dsimp only [LlloyLaw.tests]
    have hv1c : cmi xorOriginLaw.joint xorOriginLaw.v₁c xorOriginLaw.z₁
        (fun ω => (xorOriginLaw.f₀ ω, xorOriginLaw.k₁ ω, xorOriginLaw.k₂ ω, xorOriginLaw.yCSI ω)) = 0 :=
      cmi_zero_of_det_left _ _ _ _ (fun p => boolToFin2 (p.2.2.2.2 0).1)
        (fun ω hp => (origin_pmf_pos hp).2.2.2.2.2.1)
    have hv2c : cmi xorOriginLaw.joint xorOriginLaw.v₂c xorOriginLaw.z₂
        (fun ω => (xorOriginLaw.f₀ ω, xorOriginLaw.k₁ ω, xorOriginLaw.k₂ ω, xorOriginLaw.yCSI ω, xorOriginLaw.v₁c ω)) = 0 :=
      cmi_zero_of_det_left _ _ _ _ (fun p => boolToFin2 (p.2.2.2.1.2 0).2)
        (fun ω hp => (origin_pmf_pos hp).2.2.2.2.2.2)
    rw [hv1c, hv2c, cmi_subsingleton_left' _ xorOriginLaw.v₁p, cmi_subsingleton_left' _ xorOriginLaw.v₂p]
    have hmi : mi xorOriginLaw.joint (fun ω => (xorOriginLaw.k₁ ω, xorOriginLaw.k₂ ω)) xorOriginLaw.yCSI = 1 := by
      rw [mi_unfold]
      have hA : shannonEntropy (xorOriginLaw.joint.map (fun ω => (xorOriginLaw.k₁ ω, xorOriginLaw.k₂ ω))) = 2 := by
        rw [origin_H_push _ Prod.fst
          (fun p => ((strat1ToBool p.1 : Bool), (strat1ToBool p.2 : Bool)))
          (by rintro ⟨k1a, k2a⟩ ⟨k1b, k2b⟩ h; dsimp only at h; simp only [Prod.mk.injEq] at h
              exact Prod.ext (strat1ToBool_inj h.1) (strat1ToBool_inj h.2))
          (fun ω hp => by simp [(origin_pmf_pos hp).1, (origin_pmf_pos hp).2.1]; exact ⟨rfl, rfl⟩)]
        rw [hP4_fst, Bridge.shannonEntropy_prod, fair_entropy]; norm_num
      have hB : shannonEntropy (xorOriginLaw.joint.map xorOriginLaw.yCSI) = 3 := by
        rw [origin_H_push _ (fun t => (output t.1, t.2.1, t.2.2))
          (fun p => ((p.1 0 : Bool), (p.2 0).1, (p.2 0).2))
          (by rintro ⟨y1, s1⟩ ⟨y2, s2⟩ h
              have hy : y1 0 = y2 0 := (Prod.mk.inj h).1
              have hs1 : (s1 0).1 = (s2 0).1 := (Prod.mk.inj (Prod.mk.inj h).2).1
              have hs2 : (s1 0).2 = (s2 0).2 := (Prod.mk.inj (Prod.mk.inj h).2).2
              refine Prod.ext ?_ ?_ <;> (funext i; fin_cases i)
              · exact hy
              · exact Prod.ext hs1 hs2)
          (fun ω hp => by simp [LlloyLaw.yCSI, (origin_pmf_pos hp).2.2.1])]
        exact hH3 _ ⟨⟨fun t => ((output t.1, t.2.1, t.2.2), t.1.1),
          fun p => ((p.2, p.2 ^^ p.1.1), (p.1.2.1, p.1.2.2)),
          fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => by cases a <;> cases b <;> rfl,
          fun ⟨⟨y, c, d⟩, a⟩ => by cases a <;> cases y <;> rfl⟩, fun _ => rfl⟩
      have hC : shannonEntropy (xorOriginLaw.joint.map (fun ω => ((xorOriginLaw.k₁ ω, xorOriginLaw.k₂ ω), xorOriginLaw.yCSI ω))) = 4 := by
        rw [origin_H_push _ (fun t => (t.1.1, t.1.2, output t.1, t.2.1, t.2.2))
          (fun p => ((strat1ToBool p.1.1 : Bool), (strat1ToBool p.1.2 : Bool), (p.2.1 0 : Bool), (p.2.2 0).1, (p.2.2 0).2))
          (by rintro ⟨⟨k1a, k2a⟩, ⟨y1, s1⟩⟩ ⟨⟨k1b, k2b⟩, ⟨y2, s2⟩⟩ h
              have hk1 : strat1ToBool k1a = strat1ToBool k1b := (Prod.mk.inj h).1
              have hk2 : strat1ToBool k2a = strat1ToBool k2b := (Prod.mk.inj (Prod.mk.inj h).2).1
              have hy : y1 0 = y2 0 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
              have hs1 : (s1 0).1 = (s2 0).1 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2).1
              have hs2 : (s1 0).2 = (s2 0).2 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2).2
              refine Prod.ext (Prod.ext (strat1ToBool_inj hk1) (strat1ToBool_inj hk2)) (Prod.ext ?_ ?_) <;> (funext i; fin_cases i)
              · exact hy
              · exact Prod.ext hs1 hs2)
          (fun ω hp => by obtain ⟨hk1, hk2, hy, _, _, _, _⟩ := origin_pmf_pos hp; simp [LlloyLaw.yCSI, hk1, hk2, hy]; exact ⟨rfl, rfl⟩)]
        rw [shannonEntropy_map_inj P4 (by
          rintro ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩ ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩ h; dsimp only at h; simp only [Prod.mk.injEq] at h
          exact Prod.ext (Prod.ext h.1 h.2.1) (Prod.ext h.2.2.2.1 h.2.2.2.2)), hH4]
      rw [hA, hB, hC]; norm_num
    linarith
  -- 7-8. loss₁ = loss₂ = 0
  have hloss1 : xorOriginLaw.tests.loss₁ = 0 := by
    dsimp only [LlloyLaw.tests]
    refine Finset.sum_eq_zero fun ω _ => ?_
    by_cases hp : xorOriginLaw.joint.pmf ω = 0
    · simp [hp]
    · obtain ⟨_, _, _, hz1, _, _, hv2⟩ := origin_pmf_pos hp
      have h0 : ((∑ i : Fin 1, general.d₁ (xorOriginLaw.s ω i)
          (xorOriginLaw.est₁ (xorOriginLaw.k₁ ω) (xorOriginLaw.u₂ ω) (xorOriginLaw.z₁ ω) (xorOriginLaw.v₂c ω) i)) / (1 : ℝ)) = 0 := by
        rw [Fin.sum_univ_one, div_one]
        have hd : general.d₁ (xorOriginLaw.s ω 0)
            (xorOriginLaw.est₁ (xorOriginLaw.k₁ ω) (xorOriginLaw.u₂ ω) (xorOriginLaw.z₁ ω) (xorOriginLaw.v₂c ω) 0) =
            andLoss (xorOriginLaw.s ω 0).1 (xorOriginLaw.s ω 0).2 ((xorOriginLaw.z₁ ω 0).1, fin2ToBool (xorOriginLaw.v₂c ω)) := rfl
        rw [hd, hz1, hv2, fin2ToBool_boolToFin2]
        simp [andLoss]
      exact mul_eq_zero_of_right _ h0
  have hloss2 : xorOriginLaw.tests.loss₂ = 0 := by
    dsimp only [LlloyLaw.tests]
    refine Finset.sum_eq_zero fun ω _ => ?_
    by_cases hp : xorOriginLaw.joint.pmf ω = 0
    · simp [hp]
    · obtain ⟨_, _, _, _, hz2, hv1, _⟩ := origin_pmf_pos hp
      have h0 : ((∑ i : Fin 1, general.d₂ (xorOriginLaw.s ω i)
          (xorOriginLaw.est₂ (xorOriginLaw.k₂ ω) (xorOriginLaw.u₁ ω) (xorOriginLaw.z₂ ω) (xorOriginLaw.v₁c ω) i)) / (1 : ℝ)) = 0 := by
        rw [Fin.sum_univ_one, div_one]
        have hd : general.d₂ (xorOriginLaw.s ω 0)
            (xorOriginLaw.est₂ (xorOriginLaw.k₂ ω) (xorOriginLaw.u₁ ω) (xorOriginLaw.z₂ ω) (xorOriginLaw.v₁c ω) 0) =
            andLoss (xorOriginLaw.s ω 0).2 (xorOriginLaw.s ω 0).1 (fin2ToBool (xorOriginLaw.v₁c ω), (xorOriginLaw.z₂ ω 0).1) := rfl
        rw [hd, hz2, hv1, fin2ToBool_boolToFin2]
        simp [andLoss, Bool.and_comm]
      exact mul_eq_zero_of_right _ h0
  exact tests_eq_of_fields' (by rw [hcrib1, he_crib1]) (by rw [hcrib2, he_crib2])
    (by rw [hown1]; rfl) (by rw [hown2]; rfl) (by rw [hboth]; rfl)
    (by rw [hout, he_out]) (by rw [hloss1, echoTests, exposed_loss])
    (by rw [hloss2, echoTests, exposed_loss])

theorem echo_origin_mem_llloy :
    echoTests exposeBit exposeBit readBit readBit ∈ llloyTests general 1 :=
  ⟨xorOriginLaw, xorOriginLaw_tests_eq.symm⟩

end Xor

open Lean in
run_cmd do
  for n in #[``Xor.xorOriginLaw, ``Xor.xorOriginLaw_tests_eq, ``Xor.echo_origin_mem_llloy] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
