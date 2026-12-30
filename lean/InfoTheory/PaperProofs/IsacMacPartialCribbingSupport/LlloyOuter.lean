import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.XorGeneral
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.EntropyChain
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.OuterSlice
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Known.Operational EntropyChain Packing
open scoped Classical

namespace GeneralChannel

/-- Standard rate-distortion function f_{k,R-D}(D) (Liu et al., 2025, eq. (17)). -/
def rateDistortion {S S' : Type} [Fintype S] [Fintype S']
    (pS : ProbDist S) (d : S → S' → ℝ) (D : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ K : S → ProbDist S',
    (∑ s : S, pS.pmf s * ∑ a : S', (K s).pmf a * d s a) ≤ D ∧
    r = mutualInfo (join pS K) }

theorem rateDistortion_le {S S' : Type} [Fintype S] [Fintype S']
    (pS : ProbDist S) (d : S → S' → ℝ) (D : ℝ) (K : S → ProbDist S')
    (hD : (∑ s : S, pS.pmf s * ∑ a : S', (K s).pmf a * d s a) ≤ D) :
    rateDistortion pS d D ≤ mutualInfo (join pS K) := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨K', _, rfl⟩
    exact Bridge.mutualInfo_nonneg _
  · exact ⟨K, hD, rfl⟩

/-- Auxiliary joint law and genie-aided estimators for the outer bounds of
Kobayashi et al. (2019, Thm. 1) and Liu et al. (2025, Thm. 3, eqs. (20)-(23)). -/
structure OuterLaw (C : GeneralChannel) where
  nQ : ℕ
  nT : ℕ
  hQ : nQ ≤ Fintype.card C.X₁ * Fintype.card C.X₂ + 5
  hT : nT ≤ (Fintype.card C.X₁ * Fintype.card C.X₂ + 3) * (Fintype.card C.X₁ * Fintype.card C.X₂ + 5)
  pQT : ProbDist (Fin nQ × Fin nT)
  pX : Fin nT → ProbDist (C.X₁ × C.X₂)
  genie₁ : C.X₁ → C.X₂ → C.Z₁ → C.Z₂ → C.S₁
  genie₂ : C.X₁ → C.X₂ → C.Z₁ → C.Z₂ → C.S₂

namespace OuterLaw
variable {C : GeneralChannel} (L : OuterLaw C)

abbrev Sample (L : OuterLaw C) :=
  (Fin L.nQ × Fin L.nT) × (C.X₁ × C.X₂) × C.S × (C.Y × C.Z₁ × C.Z₂)

def q (ω : L.Sample) : Fin L.nQ := ω.1.1
def t (ω : L.Sample) : Fin L.nT := ω.1.2
def x₁ (ω : L.Sample) : C.X₁ := ω.2.1.1
def x₂ (ω : L.Sample) : C.X₂ := ω.2.1.2
def s (ω : L.Sample) : C.S := ω.2.2.1
def y (ω : L.Sample) : C.Y := ω.2.2.2.1
def z₁ (ω : L.Sample) : C.Z₁ := ω.2.2.2.2.1
def z₂ (ω : L.Sample) : C.Z₂ := ω.2.2.2.2.2
def yCSI (ω : L.Sample) : C.Y × C.S := (L.y ω, L.s ω)

/-- Joint law P_{QT} P_{X₁X₂|T} P_S P_{YZ₁Z₂|X₁X₂S} (Liu et al., 2025, eq. (23)). -/
def joint : ProbDist L.Sample where
  pmf ω :=
    L.pQT.pmf (L.q ω, L.t ω) *
    (L.pX (L.t ω)).pmf (L.x₁ ω, L.x₂ ω) *
    C.pS.pmf (L.s ω) *
    (C.W (L.x₁ ω, L.x₂ ω, L.s ω)).pmf (L.y ω, L.z₁ ω, L.z₂ ω)
  nonneg ω :=
    mul_nonneg (mul_nonneg (mul_nonneg (L.pQT.nonneg _) ((L.pX _).nonneg _))
      (C.pS.nonneg _)) ((C.W _).nonneg _)
  sum_one := by
    simp only [Sample, q, t, x₁, x₂, s, y, z₁, z₂]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (α₁ := C.X₁ × C.X₂)]
    simp_rw [Fintype.sum_prod_type (α₁ := C.S)]
    simp only [Prod.mk.eta, ← mul_sum, ProbDist.sum_one, mul_one]

def genieDist₁ : ℝ :=
  ∑ ω : L.Sample, L.joint.pmf ω * C.d₁ (L.s ω) (L.genie₁ (L.x₁ ω) (L.x₂ ω) (L.z₁ ω) (L.z₂ ω))

def genieDist₂ : ℝ :=
  ∑ ω : L.Sample, L.joint.pmf ω * C.d₂ (L.s ω) (L.genie₂ (L.x₁ ω) (L.x₂ ω) (L.z₁ ω) (L.z₂ ω))

/-- Core outer-bound constraints shared by KHKC (2019, Thm. 1) and LLLOY (2025, Thm. 3):
rate cuts (20a)-(20d), dependence balance (21), and genie-aided distortions (16). -/
def admitsKhkc (x : Point) : Prop :=
  0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2.1 ∧ 0 ≤ x.2.2.2 ∧
  x.1 ≤ cmi L.joint L.x₁ (fun ω => (L.yCSI ω, L.z₁ ω, L.z₂ ω)) (fun ω => (L.x₂ ω, L.t ω)) ∧
  x.2.1 ≤ cmi L.joint L.x₂ (fun ω => (L.yCSI ω, L.z₁ ω, L.z₂ ω)) (fun ω => (L.x₁ ω, L.t ω)) ∧
  x.1 + x.2.1 ≤ cmi L.joint (fun ω => (L.x₁ ω, L.x₂ ω)) (fun ω => (L.yCSI ω, L.z₁ ω, L.z₂ ω)) L.t ∧
  x.1 + x.2.1 ≤ mi L.joint (fun ω => (L.x₁ ω, L.x₂ ω)) L.yCSI ∧
  cmi L.joint L.x₁ L.x₂ L.t ≤ cmi L.joint L.x₁ L.x₂ (fun ω => (L.z₁ ω, L.z₂ ω, L.t ω)) ∧
  L.genieDist₁ ≤ x.2.2.1 ∧
  L.genieDist₂ ≤ x.2.2.2

/-- Additional rate-distortion sensing constraints (22) of Liu et al. (2025, Thm. 3). -/
def admitsLlloy (x : Point) : Prop :=
  L.admitsKhkc x ∧
  rateDistortion C.pS C.d₁ x.2.2.1 ≤
    cmi L.joint (fun ω => (L.s ω, L.x₂ ω)) L.z₁ (fun ω => (L.x₁ ω, L.q ω)) ∧
  rateDistortion C.pS C.d₂ x.2.2.2 ≤
    cmi L.joint (fun ω => (L.s ω, L.x₁ ω)) L.z₂ (fun ω => (L.x₂ ω, L.q ω))

theorem map_s : L.joint.map L.s = C.pS := by
  apply probDist_eq_of_pmf; intro s'
  simp only [ProbDist.map]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ qt : Fin L.nQ × Fin L.nT,
      ∑ r : (C.X₁ × C.X₂) × C.S × (C.Y × C.Z₁ × C.Z₂),
        (if L.s (qt, r) = s' then L.joint.pmf (qt, r) else 0) =
      L.pQT.pmf qt * C.pS.pmf s' := by
    intro qt
    rw [Fintype.sum_prod_type]
    have h2 : ∀ x : C.X₁ × C.X₂,
        ∑ r : C.S × (C.Y × C.Z₁ × C.Z₂),
          (if L.s (qt, x, r) = s' then L.joint.pmf (qt, x, r) else 0) =
        L.pQT.pmf qt * (L.pX qt.2).pmf x * C.pS.pmf s' := by
      intro x
      rw [Fintype.sum_prod_type, Finset.sum_eq_single s']
      · simp only [joint, q, t, x₁, x₂, s, y, z₁, z₂, ↓reduceIte, Prod.mk.eta, ← mul_sum, ProbDist.sum_one, mul_one]
      · intro s'' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [s, hne]
      · intro h; exact absurd (mem_univ s') h
    simp_rw [h2]
    calc
      ∑ x : C.X₁ × C.X₂, L.pQT.pmf qt * (L.pX qt.2).pmf x * C.pS.pmf s'
        = L.pQT.pmf qt * (∑ x : C.X₁ × C.X₂, (L.pX qt.2).pmf x) * C.pS.pmf s' := by
          rw [mul_sum, sum_mul]
      _ = L.pQT.pmf qt * C.pS.pmf s' := by rw [ProbDist.sum_one, mul_one]
  calc
    _ = ∑ qt : Fin L.nQ × Fin L.nT, L.pQT.pmf qt * C.pS.pmf s' := Finset.sum_congr rfl fun qt _ => h1 qt
    _ = C.pS.pmf s' := by rw [← sum_mul, ProbDist.sum_one, one_mul]

theorem map_x_s :
    L.joint.map (fun ω => ((L.x₁ ω, L.x₂ ω), L.s ω)) =
    (L.joint.map (fun ω => (L.x₁ ω, L.x₂ ω))).prod C.pS := by
  apply probDist_eq_of_pmf; rintro ⟨x', s'⟩
  have hL : (L.joint.map (fun ω => ((L.x₁ ω, L.x₂ ω), L.s ω))).pmf (x', s') =
      (∑ qt : Fin L.nQ × Fin L.nT, L.pQT.pmf qt * (L.pX qt.2).pmf x') * C.pS.pmf s' := by
    simp only [ProbDist.map]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ qt : Fin L.nQ × Fin L.nT,
        ∑ r : (C.X₁ × C.X₂) × C.S × (C.Y × C.Z₁ × C.Z₂),
          (if ((L.x₁ (qt, r), L.x₂ (qt, r)), L.s (qt, r)) = (x', s') then L.joint.pmf (qt, r) else 0) =
        L.pQT.pmf qt * (L.pX qt.2).pmf x' * C.pS.pmf s' := by
      intro qt
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x']
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single s']
        · simp only [joint, q, t, x₁, x₂, s, y, z₁, z₂, Prod.mk.eta, ↓reduceIte, ← mul_sum, ProbDist.sum_one, mul_one]
        · intro s'' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [s, hne]
        · intro h; exact absurd (mem_univ s') h
      · intro x'' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [x₁, x₂, hne]
      · intro h; exact absurd (mem_univ x') h
    refine (Finset.sum_congr rfl fun qt _ => by convert h1 qt).trans ?_
    rw [← sum_mul]
  have hX : (L.joint.map (fun ω => (L.x₁ ω, L.x₂ ω))).pmf x' =
      ∑ qt : Fin L.nQ × Fin L.nT, L.pQT.pmf qt * (L.pX qt.2).pmf x' := by
    simp only [ProbDist.map]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun qt _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x']
    · rw [Fintype.sum_prod_type]
      simp only [joint, q, t, x₁, x₂, s, y, z₁, z₂, Prod.mk.eta, ↓reduceIte, ← mul_sum, ProbDist.sum_one, mul_one]
    · intro x'' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [x₁, x₂, hne]
    · intro h; exact absurd (mem_univ x') h
  simp only [ProbDist.prod]
  rw [hL, hX]

theorem mi_x_yCSI_le_H_y :
    mi L.joint (fun ω => (L.x₁ ω, L.x₂ ω)) L.yCSI ≤ shannonEntropy (L.joint.map L.y) := by
  rw [mi_unfold]
  have hYS : shannonEntropy (L.joint.map L.yCSI) ≤
      shannonEntropy (L.joint.map L.y) + shannonEntropy C.pS := by
    have hfst : (L.joint.map L.yCSI).fst = L.joint.map L.y := by
      apply probDist_eq_of_pmf; intro y'
      simp only [ProbDist.fst, ProbDist.map, yCSI]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single (L.s ω)]
      · simp
      · intro s' _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (mem_univ (L.s ω)) h
    have hsnd : (L.joint.map L.yCSI).snd = C.pS := by
      rw [← L.map_s]
      apply probDist_eq_of_pmf; intro s'
      simp only [ProbDist.snd, ProbDist.map, yCSI]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single (L.y ω)]
      · simp
      · intro y' _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (mem_univ (L.y ω)) h
    have hle := Known.shannonEntropy_le_add (L.joint.map L.yCSI)
    rwa [hfst, hsnd] at hle
  have hXYS : shannonEntropy (L.joint.map (fun ω => (L.x₁ ω, L.x₂ ω))) + shannonEntropy C.pS ≤
      shannonEntropy (L.joint.map (fun ω => ((L.x₁ ω, L.x₂ ω), L.yCSI ω))) := by
    rw [← Bridge.shannonEntropy_prod, ← L.map_x_s]
    have hrearr : shannonEntropy (L.joint.map (fun ω => ((L.x₁ ω, L.x₂ ω), L.yCSI ω))) =
        shannonEntropy (L.joint.map (fun ω => (((L.x₁ ω, L.x₂ ω), L.s ω), L.y ω))) := by
      have hcomp := shannonEntropy_map_comp_inj L.joint
        (X := fun ω => ((L.x₁ ω, L.x₂ ω), L.yCSI ω))
        (f := fun p : (C.X₁ × C.X₂) × (C.Y × C.S) => ((p.1, p.2.2), p.2.1))
        (by
          rintro ⟨x₁, y₁, s₁⟩ ⟨x₂, y₂, s₂⟩ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1.1 (Prod.ext h.2 h.1.2))
      exact hcomp.symm
    rw [hrearr]
    have hfst : (L.joint.map (fun ω => (((L.x₁ ω, L.x₂ ω), L.s ω), L.y ω))).fst =
        L.joint.map (fun ω => ((L.x₁ ω, L.x₂ ω), L.s ω)) := by
      apply probDist_eq_of_pmf; intro xs
      simp only [ProbDist.fst, ProbDist.map]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.sum_eq_single (L.y ω)]
      · simp
      · intro y' _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (mem_univ (L.y ω)) h
    rw [← hfst]
    exact Known.shannonEntropy_fst_le _
  linarith

end OuterLaw

/-- KHKC cuts with the larger auxiliary alphabet allowed by LLLOY.
This common relaxation suffices for the sum-rate upper bound. -/
def khkcRelaxed (C : GeneralChannel) : Set Point :=
  { x | ∃ L : OuterLaw C, L.admitsKhkc x }

/-- KHKC outer bound with the seven-symbol limit of Kobayashi et al.
(2019, Theorem 1). The extra Q coordinate is marginalized in every test. -/
def khkcOuter (C : GeneralChannel) : Set Point :=
  { x | ∃ L : OuterLaw C, L.nT ≤ 7 ∧ L.admitsKhkc x }

/-- LLLOY outer bound O_LLLOY (Liu et al., 2025, Thm. 3). -/
def llloyOuter (C : GeneralChannel) : Set Point :=
  { x | ∃ L : OuterLaw C, L.admitsLlloy x }

theorem llloyOuter_subset_khkcRelaxed (C : GeneralChannel) :
    C.llloyOuter ⊆ C.khkcRelaxed := by
  rintro x ⟨L, hL, _, _⟩
  exact ⟨L, hL⟩

end GeneralChannel

namespace Xor

/-- Zero-distortion rate slice of O_LLLOY on the binary XOR-AND ISAC MAC. -/
def llloyOuterZero : Set (ℝ × ℝ) := { r | (r.1, r.2, 0, 0) ∈ general.llloyOuter }

/-- Zero-distortion rate slice of O_KHKC on the binary XOR-AND ISAC MAC. -/
def khkcOuterZero : Set (ℝ × ℝ) := { r | (r.1, r.2, 0, 0) ∈ general.khkcOuter }

/-- Fair independent-input witness for O_LLLOY on the binary XOR-AND channel. -/
def fairOuterLaw : GeneralChannel.OuterLaw general where
  nQ := 1
  nT := 1
  hQ := by decide
  hT := by decide
  pQT := ProbDist.uniform
  pX := fun _ => fair.prod fair
  genie₁ := fun _ _ z₁ z₂ => genie z₁ z₂
  genie₂ := fun _ _ z₁ z₂ => genie z₁ z₂

private theorem relaxed_subset_outer :
    { r : ℝ × ℝ | (r.1, r.2, 0, 0) ∈ general.khkcRelaxed } ⊆ outer := by
  rintro ⟨a, b⟩ ⟨L, ha, hb, _, _, _, _, _, hsum, _, _, _⟩
  rw [outer_triangle]
  exact ⟨ha, hb, hsum.trans (L.mi_x_yCSI_le_H_y.trans (bit_bound _))⟩

private theorem fairOuter_map_xs :
    fairOuterLaw.joint.map (fun ω => (((fairOuterLaw.x₁ ω : Bool), (fairOuterLaw.x₂ ω : Bool)),
      (fairOuterLaw.s ω : Pair))) =
    (fair.prod fair).prod (fair.prod fair) := by
  have hxs := fairOuterLaw.map_x_s
  refine hxs.trans (congrArg (fun p => ProbDist.prod p (fair.prod fair)) ?_)
  apply probDist_eq_of_pmf; intro x'
  have : Subsingleton (Fin fairOuterLaw.nQ × Fin fairOuterLaw.nT) := by dsimp [fairOuterLaw]; infer_instance
  simp only [ProbDist.map]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (((0 : Fin 1), (0 : Fin 1)) : Fin fairOuterLaw.nQ × Fin fairOuterLaw.nT)
    (fun x _ h => absurd (Subsingleton.elim x _) h) (fun h => absurd (mem_univ _) h)]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x']
  · rw [Fintype.sum_prod_type]
    have hunif : (ProbDist.uniform : ProbDist (Fin 1 × Fin 1)).pmf (0, 0) = 1 := by simp [ProbDist.uniform]
    simp only [GeneralChannel.OuterLaw.joint, GeneralChannel.OuterLaw.q, GeneralChannel.OuterLaw.t,
      GeneralChannel.OuterLaw.x₁, GeneralChannel.OuterLaw.x₂, GeneralChannel.OuterLaw.s,
      GeneralChannel.OuterLaw.y, GeneralChannel.OuterLaw.z₁, GeneralChannel.OuterLaw.z₂,
      fairOuterLaw, hunif, one_mul, Prod.mk.eta, ↓reduceIte, ← mul_sum, ProbDist.sum_one, mul_one]
    rfl
  · intro x'' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [GeneralChannel.OuterLaw.x₁, GeneralChannel.OuterLaw.x₂, hne]
  · intro h; exact absurd (mem_univ x') h

private theorem fairOuter_pmf_pos_eq {ω : fairOuterLaw.Sample}
    (h : fairOuterLaw.joint.pmf ω ≠ 0) :
    fairOuterLaw.y ω = output (fairOuterLaw.x₁ ω, fairOuterLaw.x₂ ω) ∧
    fairOuterLaw.z₁ ω = ((fairOuterLaw.s ω).1, fairOuterLaw.x₂ ω) ∧
    fairOuterLaw.z₂ ω = ((fairOuterLaw.s ω).2, fairOuterLaw.x₁ ω) := by
  have hne : (general.W (fairOuterLaw.x₁ ω, fairOuterLaw.x₂ ω, fairOuterLaw.s ω)).pmf
      (fairOuterLaw.y ω, fairOuterLaw.z₁ ω, fairOuterLaw.z₂ ω) ≠ 0 :=
    right_ne_zero_of_mul h
  simp only [general, diracDist] at hne
  by_contra hcon
  apply hne
  rw [ite_eq_right_iff]
  intro heq
  exfalso; apply hcon
  simp only [Prod.mk.injEq] at heq
  exact ⟨heq.1, heq.2.1, heq.2.2⟩

private abbrev fairOuterProj (ω : fairOuterLaw.Sample) : Pair × Pair :=
  ((fairOuterLaw.x₁ ω, fairOuterLaw.x₂ ω), fairOuterLaw.s ω)

private theorem fairOuter_map_eq_push {α : Type} [Fintype α]
    (f : fairOuterLaw.Sample → α) (g : Pair × Pair → α)
    (hfg : ∀ ω, fairOuterLaw.joint.pmf ω ≠ 0 → f ω = g (fairOuterProj ω)) :
    fairOuterLaw.joint.map f = ((fair.prod fair).prod (fair.prod fair)).map g := by
  have hxs : fairOuterLaw.joint.map fairOuterProj = (fair.prod fair).prod (fair.prod fair) :=
    fairOuter_map_xs
  rw [← hxs, EntropyChain.map_comp]
  apply probDist_eq_of_pmf; intro a
  simp only [ProbDist.map, Function.comp_apply]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hp : fairOuterLaw.joint.pmf ω = 0
  · simp [hp]
  · rw [hfg ω hp]

private theorem fairOuter_H_push {α β : Type} [Fintype α] [Fintype β]
    (f : fairOuterLaw.Sample → α) (g : Pair × Pair → β) (e : α → β)
    (he : Function.Injective e)
    (hfg : ∀ ω, fairOuterLaw.joint.pmf ω ≠ 0 → e (f ω) = g (fairOuterProj ω)) :
    shannonEntropy (fairOuterLaw.joint.map f) =
    shannonEntropy (((fair.prod fair).prod (fair.prod fair)).map g) := by
  rw [← shannonEntropy_map_inj _ he, EntropyChain.map_comp]
  exact congrArg shannonEntropy (fairOuter_map_eq_push (e ∘ f) g hfg)

private theorem rateDistortion_xor_zero_le_one :
    GeneralChannel.rateDistortion general.pS general.d₁ 0 ≤ 1 ∧
    GeneralChannel.rateDistortion general.pS general.d₂ 0 ≤ 1 := by
  let K : Pair → ProbDist Pair := fun s => diracDist (true, andBit s)
  have hmi : mutualInfo (join general.pS K) ≤ 1 := by
    have h1 : (join general.pS K).snd = general.pS.map (fun s => (true, andBit s)) := by
      apply probDist_eq_of_pmf; intro a
      simp only [ProbDist.snd, join, K, diracDist, ProbDist.map]
      refine Finset.sum_congr rfl fun s _ => by
        by_cases h : a = (true, andBit s)
        · subst h; simp
        · simp [h, Ne.symm h]
    calc
      mutualInfo (join general.pS K) ≤ shannonEntropy (join general.pS K).snd :=
        Known.mutualInfo_le_entropy_snd _
      _ = shannonEntropy (general.pS.map andBit) := by
        rw [h1]
        exact shannonEntropy_map_comp_inj general.pS (X := andBit) (f := fun b => (true, b))
          (fun _ _ h => (Prod.mk.inj h).2)
      _ ≤ 1 := bit_bound _
  have hd1 : (∑ s : Pair, general.pS.pmf s * ∑ a : Pair, (K s).pmf a * general.d₁ s a) ≤ 0 := by
    refine le_of_eq (Finset.sum_eq_zero fun s _ => mul_eq_zero_of_right _ ?_)
    refine Finset.sum_eq_zero fun a _ => ?_
    simp only [K, diracDist, general]
    split
    · next h => subst h; rw [and_code s, mul_zero]
    · simp
  have hd2 : (∑ s : Pair, general.pS.pmf s * ∑ a : Pair, (K s).pmf a * general.d₂ s a) ≤ 0 := by
    refine le_of_eq (Finset.sum_eq_zero fun s _ => mul_eq_zero_of_right _ ?_)
    refine Finset.sum_eq_zero fun a _ => ?_
    simp only [K, diracDist, general]
    split
    · next h =>
      subst h
      have : andLoss s.2 s.1 (true, andBit s) = 0 := by
        simp [andLoss, andBit, Bool.and_comm]
      rw [this, mul_zero]
    · simp
  exact ⟨(GeneralChannel.rateDistortion_le _ _ _ K hd1).trans hmi,
         (GeneralChannel.rateDistortion_le _ _ _ K hd2).trans hmi⟩

private theorem fair_admits {a b : ℝ} (hab : (a,b) ∈ outer) :
    fairOuterLaw.admitsLlloy (a,b,0,0) := by
  rw [outer_triangle] at hab
  obtain ⟨ha, hb, hsum⟩ := hab
  have : Subsingleton (Fin fairOuterLaw.nT) := by dsimp [fairOuterLaw]; infer_instance
  have : Subsingleton (Fin fairOuterLaw.nQ) := by dsimp [fairOuterLaw]; infer_instance
  let P4 := (fair.prod fair).prod (fair.prod fair)
  have hH4 : shannonEntropy P4 = 4 := by
    simp [P4, Bridge.shannonEntropy_prod, fair_entropy]; norm_num
  have hP4_map_x : P4.map Prod.fst = fair.prod fair := by
    apply probDist_eq_of_pmf; intro x
    simp only [ProbDist.map, P4]
    rw [Fintype.sum_prod_type (α₁ := Pair), Finset.sum_eq_single x]
    · simp only [↓reduceIte]
      have : ∀ s : Pair, ((fair.prod fair).prod (fair.prod fair)).pmf (x, s) =
          (fair.prod fair).pmf x * (fair.prod fair).pmf s := fun _ => rfl
      simp_rw [this, ← mul_sum, ProbDist.sum_one, mul_one]
    · intro x' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (mem_univ x) h
  have hP4_map_x₁ : P4.map (fun t => t.1.1) = fair := by
    have : (fun t : Pair × Pair => t.1.1) = Prod.fst ∘ Prod.fst := rfl
    rw [this, ← map_comp, hP4_map_x, fair_project Prod.fst (.inl rfl)]
  have hP4_map_x₂ : P4.map (fun t => t.1.2) = fair := by
    have : (fun t : Pair × Pair => t.1.2) = Prod.snd ∘ Prod.fst := rfl
    rw [this, ← map_comp, hP4_map_x, fair_project Prod.snd (.inr (.inl rfl))]
  have hP4_map_s : P4.map Prod.snd = fair.prod fair := by
    apply probDist_eq_of_pmf; intro s
    simp only [ProbDist.map, P4]
    rw [Fintype.sum_prod_type (α₁ := Pair), Finset.sum_comm, Finset.sum_eq_single s]
    · simp only [↓reduceIte]
      have : ∀ x : Pair, ((fair.prod fair).prod (fair.prod fair)).pmf (x, s) =
          (fair.prod fair).pmf x * (fair.prod fair).pmf s := fun _ => rfl
      simp_rw [this, ← sum_mul, ProbDist.sum_one, one_mul]
    · intro s' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (mem_univ s) h
  have hP4_map_y : P4.map (fun t => output t.1) = fair := by
    have : (fun t : Pair × Pair => output t.1) = output ∘ Prod.fst := rfl
    rw [this, ← map_comp, hP4_map_x, fair_project output (.inr (.inr rfl))]
  -- Compute the 4 rate bounds and 2 RD bounds cleanly from P4 via fairOuter_H_push
  have hR1 : cmi fairOuterLaw.joint fairOuterLaw.x₁
      (fun ω => (fairOuterLaw.yCSI ω, fairOuterLaw.z₁ ω, fairOuterLaw.z₂ ω))
      (fun ω => (fairOuterLaw.x₂ ω, fairOuterLaw.t ω)) = 1 := by
    rw [cmi_unfold]
    have h1 : shannonEntropy (fairOuterLaw.joint.map (fun ω => (fairOuterLaw.x₁ ω, fairOuterLaw.x₂ ω, fairOuterLaw.t ω))) = 2 := by
      rw [fairOuter_H_push _ Prod.fst (fun p => ((p.1 : Bool), (p.2.1 : Bool)))
        (by rintro ⟨a1, b1, t1⟩ ⟨a2, b2, t2⟩ h; cases h; exact Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))) (fun _ _ => rfl)]
      rw [hP4_map_x, Bridge.shannonEntropy_prod, fair_entropy]; norm_num
    have h2 : shannonEntropy (fairOuterLaw.joint.map (fun ω => ((fairOuterLaw.yCSI ω, fairOuterLaw.z₁ ω, fairOuterLaw.z₂ ω), fairOuterLaw.x₂ ω, fairOuterLaw.t ω))) = 4 := by
      rw [fairOuter_H_push _ (fun t => (((output t.1, t.2), (t.2.1, t.1.2), (t.2.2, t.1.1)), t.1.2))
        (fun p => (p.1, p.2.1))
        (by rintro ⟨a1, b1, t1⟩ ⟨a2, b2, t2⟩ h; cases h; exact Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)))
        (fun ω hp => by obtain ⟨hy, hz1, hz2⟩ := fairOuter_pmf_pos_eq hp; simp [GeneralChannel.OuterLaw.yCSI, hy, hz1, hz2]; rfl)]
      rw [shannonEntropy_map_inj P4 (by
        rintro ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩ ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.1.2.2.2 h.2) (Prod.ext h.1.2.1.1 h.1.2.2.1)), hH4]
    have h3 : shannonEntropy (fairOuterLaw.joint.map (fun ω => (fairOuterLaw.x₁ ω, (fairOuterLaw.yCSI ω, fairOuterLaw.z₁ ω, fairOuterLaw.z₂ ω), fairOuterLaw.x₂ ω, fairOuterLaw.t ω))) = 4 := by
      rw [fairOuter_H_push _ (fun t => (t.1.1, ((output t.1, t.2), (t.2.1, t.1.2), (t.2.2, t.1.1)), t.1.2))
        (fun p => (p.1, p.2.1, p.2.2.1))
        (by rintro ⟨a1, b1, c1, t1⟩ ⟨a2, b2, c2, t2⟩ h; cases h; exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))))
        (fun ω hp => by obtain ⟨hy, hz1, hz2⟩ := fairOuter_pmf_pos_eq hp; simp [GeneralChannel.OuterLaw.yCSI, hy, hz1, hz2]; rfl)]
      rw [shannonEntropy_map_inj P4 (by
        rintro ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩ ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.1 h.2.2) (Prod.ext h.2.1.1.2.1 h.2.1.1.2.2)), hH4]
    have h4 : shannonEntropy (fairOuterLaw.joint.map (fun ω => (fairOuterLaw.x₂ ω, fairOuterLaw.t ω))) = 1 := by
      rw [fairOuter_H_push _ (fun t => t.1.2) (fun p => (p.1 : Bool))
        (by rintro ⟨a1, t1⟩ ⟨a2, t2⟩ h; exact Prod.ext h (Subsingleton.elim _ _)) (fun _ _ => rfl)]
      rw [hP4_map_x₂, fair_entropy]
    rw [h1, h2, h3, h4]; norm_num
  have hR2 : cmi fairOuterLaw.joint fairOuterLaw.x₂
      (fun ω => (fairOuterLaw.yCSI ω, fairOuterLaw.z₁ ω, fairOuterLaw.z₂ ω))
      (fun ω => (fairOuterLaw.x₁ ω, fairOuterLaw.t ω)) = 1 := by
    rw [cmi_unfold]
    have h1 : shannonEntropy (fairOuterLaw.joint.map (fun ω => (fairOuterLaw.x₂ ω, fairOuterLaw.x₁ ω, fairOuterLaw.t ω))) = 2 := by
      rw [fairOuter_H_push _ (fun t => (t.1.2, t.1.1)) (fun p => ((p.1 : Bool), (p.2.1 : Bool)))
        (by rintro ⟨a1, b1, t1⟩ ⟨a2, b2, t2⟩ h; cases h; exact Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))) (fun _ _ => rfl)]
      rw [show (fun t : Pair × Pair => (t.1.2, t.1.1)) = (fun x : Pair => (x.2, x.1)) ∘ Prod.fst from rfl]
      rw [shannonEntropy_map_comp_inj P4 (X := Prod.fst) (f := fun x : Pair => (x.2, x.1))
        (fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1),
        hP4_map_x, Bridge.shannonEntropy_prod, fair_entropy]; norm_num
    have h2 : shannonEntropy (fairOuterLaw.joint.map (fun ω => ((fairOuterLaw.yCSI ω, fairOuterLaw.z₁ ω, fairOuterLaw.z₂ ω), fairOuterLaw.x₁ ω, fairOuterLaw.t ω))) = 4 := by
      rw [fairOuter_H_push _ (fun t => (((output t.1, t.2), (t.2.1, t.1.2), (t.2.2, t.1.1)), t.1.1))
        (fun p => (p.1, p.2.1))
        (by rintro ⟨a1, b1, t1⟩ ⟨a2, b2, t2⟩ h; cases h; exact Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)))
        (fun ω hp => by obtain ⟨hy, hz1, hz2⟩ := fairOuter_pmf_pos_eq hp; simp [GeneralChannel.OuterLaw.yCSI, hy, hz1, hz2]; rfl)]
      rw [shannonEntropy_map_inj P4 (by
        rintro ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩ ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.2 h.1.2.1.2) (Prod.ext h.1.2.1.1 h.1.2.2.1)), hH4]
    have h3 : shannonEntropy (fairOuterLaw.joint.map (fun ω => (fairOuterLaw.x₂ ω, (fairOuterLaw.yCSI ω, fairOuterLaw.z₁ ω, fairOuterLaw.z₂ ω), fairOuterLaw.x₁ ω, fairOuterLaw.t ω))) = 4 := by
      rw [fairOuter_H_push _ (fun t => (t.1.2, ((output t.1, t.2), (t.2.1, t.1.2), (t.2.2, t.1.1)), t.1.1))
        (fun p => (p.1, p.2.1, p.2.2.1))
        (by rintro ⟨a1, b1, c1, t1⟩ ⟨a2, b2, c2, t2⟩ h; cases h; exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))))
        (fun ω hp => by obtain ⟨hy, hz1, hz2⟩ := fairOuter_pmf_pos_eq hp; simp [GeneralChannel.OuterLaw.yCSI, hy, hz1, hz2]; rfl)]
      rw [shannonEntropy_map_inj P4 (by
        rintro ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩ ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.2.2 h.1) (Prod.ext h.2.1.1.2.1 h.2.1.1.2.2)), hH4]
    have h4 : shannonEntropy (fairOuterLaw.joint.map (fun ω => (fairOuterLaw.x₁ ω, fairOuterLaw.t ω))) = 1 := by
      rw [fairOuter_H_push _ (fun t => t.1.1) (fun p => (p.1 : Bool))
        (by rintro ⟨a1, t1⟩ ⟨a2, t2⟩ h; exact Prod.ext h (Subsingleton.elim _ _)) (fun _ _ => rfl)]
      rw [hP4_map_x₁, fair_entropy]
    rw [h1, h2, h3, h4]; norm_num
  have hR12 : cmi fairOuterLaw.joint (fun ω => (fairOuterLaw.x₁ ω, fairOuterLaw.x₂ ω))
      (fun ω => (fairOuterLaw.yCSI ω, fairOuterLaw.z₁ ω, fairOuterLaw.z₂ ω)) fairOuterLaw.t = 2 := by
    let t0 : Fin fairOuterLaw.nT := (0 : Fin 1)
    have ht : fairOuterLaw.t = fun _ => t0 := funext fun ω => Subsingleton.elim _ _
    rw [ht, cmi_const_cond, mi_unfold]
    have h1 : shannonEntropy (fairOuterLaw.joint.map (fun ω => (fairOuterLaw.x₁ ω, fairOuterLaw.x₂ ω))) = 2 := by
      rw [fairOuter_H_push _ Prod.fst (fun p => ((p.1 : Bool), (p.2 : Bool)))
        (by rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h; exact h) (fun _ _ => rfl),
        hP4_map_x, Bridge.shannonEntropy_prod, fair_entropy]; norm_num
    have h2 : shannonEntropy (fairOuterLaw.joint.map (fun ω => (fairOuterLaw.yCSI ω, fairOuterLaw.z₁ ω, fairOuterLaw.z₂ ω))) = 4 := by
      rw [fairOuter_H_push _ (fun t => ((output t.1, t.2), (t.2.1, t.1.2), (t.2.2, t.1.1)))
        (fun p : (general.Y × general.S) × general.Z₁ × general.Z₂ => p) Function.injective_id
        (fun ω hp => by obtain ⟨hy, hz1, hz2⟩ := fairOuter_pmf_pos_eq hp; simp [GeneralChannel.OuterLaw.yCSI, hy, hz1, hz2]; rfl)]
      rw [shannonEntropy_map_inj P4 (by
        rintro ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩ ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.2.2.2 h.2.1.2) (Prod.ext h.2.1.1 h.2.2.1)), hH4]
    have h3 : shannonEntropy (fairOuterLaw.joint.map (fun ω => ((fairOuterLaw.x₁ ω, fairOuterLaw.x₂ ω), fairOuterLaw.yCSI ω, fairOuterLaw.z₁ ω, fairOuterLaw.z₂ ω))) = 4 := by
      rw [fairOuter_H_push _ (fun t => (t.1, (output t.1, t.2), (t.2.1, t.1.2), (t.2.2, t.1.1)))
        (fun p : (general.X₁ × general.X₂) × (general.Y × general.S) × general.Z₁ × general.Z₂ => p) Function.injective_id
        (fun ω hp => by obtain ⟨hy, hz1, hz2⟩ := fairOuter_pmf_pos_eq hp; simp [GeneralChannel.OuterLaw.yCSI, hy, hz1, hz2]; rfl)]
      rw [shannonEntropy_map_inj P4 (by
        rintro ⟨x1, s1⟩ ⟨x2, s2⟩ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 h.2.1.2), hH4]
    rw [h1, h2, h3]; norm_num
  have hY : mi fairOuterLaw.joint (fun ω => (fairOuterLaw.x₁ ω, fairOuterLaw.x₂ ω)) fairOuterLaw.yCSI = 1 := by
    rw [mi_unfold]
    have h1 : shannonEntropy (fairOuterLaw.joint.map (fun ω => (fairOuterLaw.x₁ ω, fairOuterLaw.x₂ ω))) = 2 := by
      rw [fairOuter_H_push _ Prod.fst (fun p => ((p.1 : Bool), (p.2 : Bool)))
        (by rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h; exact h) (fun _ _ => rfl),
        hP4_map_x, Bridge.shannonEntropy_prod, fair_entropy]; norm_num
    have h2 : shannonEntropy (fairOuterLaw.joint.map fairOuterLaw.yCSI) = 3 := by
      rw [fairOuter_H_push _ (fun t => (output t.1, t.2))
        (fun p : general.Y × general.S => p) Function.injective_id
        (fun ω hp => by obtain ⟨hy, _, _⟩ := fairOuter_pmf_pos_eq hp; simp [GeneralChannel.OuterLaw.yCSI, hy]; rfl)]
      have hprod : P4.map (fun t => (output t.1, t.2)) = fair.prod (fair.prod fair) := by
        apply probDist_eq_of_pmf; rintro ⟨y', s'⟩
        simp only [ProbDist.map, P4]
        rw [Fintype.sum_prod_type (α₁ := Pair)]
        have hpmf : ∀ x s : Pair, ((fair.prod fair).prod (fair.prod fair)).pmf (x, s) =
            (fair.prod fair).pmf x * (fair.prod fair).pmf s := fun _ _ => rfl
        simp_rw [hpmf]
        have : ∀ x : Pair, ∑ s : Pair, (if (output x, s) = (y', s') then
            (fair.prod fair).pmf x * (fair.prod fair).pmf s else 0) =
            (if output x = y' then (fair.prod fair).pmf x else 0) * (fair.prod fair).pmf s' := by
          intro x
          rw [Finset.sum_eq_single s']
          · by_cases h : output x = y' <;> simp [h]
          · intro s'' _ hne; simp [hne]
          · intro h; exact absurd (mem_univ s') h
        simp_rw [this]
        rw [← sum_mul]
        change (∑ x : Pair, if output x = y' then (fair.prod fair).pmf x else 0) * (fair.prod fair).pmf s' =
            fair.pmf y' * (fair.prod fair).pmf s'
        congr 1
        have hf := congrArg (fun p : ProbDist Bool => p.pmf y') (fair_project output (.inr (.inr rfl)))
        simp only [ProbDist.map] at hf
        convert hf
      rw [hprod, Bridge.shannonEntropy_prod, Bridge.shannonEntropy_prod, fair_entropy]; norm_num
    have h3 : shannonEntropy (fairOuterLaw.joint.map (fun ω => ((fairOuterLaw.x₁ ω, fairOuterLaw.x₂ ω), fairOuterLaw.yCSI ω))) = 4 := by
      rw [fairOuter_H_push _ (fun t => (t.1, output t.1, t.2))
        (fun p : (general.X₁ × general.X₂) × (general.Y × general.S) => p) Function.injective_id
        (fun ω hp => by obtain ⟨hy, _, _⟩ := fairOuter_pmf_pos_eq hp; simp [GeneralChannel.OuterLaw.yCSI, hy]; rfl)]
      rw [shannonEntropy_map_inj P4 (by
        rintro ⟨x1, s1⟩ ⟨x2, s2⟩ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 h.2.2), hH4]
    rw [h1, h2, h3]; norm_num
  have hDB : cmi fairOuterLaw.joint fairOuterLaw.x₁ fairOuterLaw.x₂ fairOuterLaw.t = 0 := by
    let t0 : Fin fairOuterLaw.nT := (0 : Fin 1)
    have ht : fairOuterLaw.t = fun _ => t0 := funext fun ω => Subsingleton.elim _ _
    rw [ht, cmi_const_cond, mi_unfold]
    rw [fairOuter_H_push _ (fun t => t.1.1) (fun b : general.X₁ => (b : Bool)) Function.injective_id (fun _ _ => rfl), hP4_map_x₁,
        fairOuter_H_push _ (fun t => t.1.2) (fun b : general.X₂ => (b : Bool)) Function.injective_id (fun _ _ => rfl), hP4_map_x₂,
        fairOuter_H_push (fun ω => (fairOuterLaw.x₁ ω, fairOuterLaw.x₂ ω)) Prod.fst
          (fun p : general.X₁ × general.X₂ => ((p.1 : Bool), (p.2 : Bool)))
          (by rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h; exact h) (fun _ _ => rfl), hP4_map_x,
        Bridge.shannonEntropy_prod, fair_entropy]; norm_num
  have hG1 : fairOuterLaw.genieDist₁ = 0 := by
    refine Finset.sum_eq_zero fun ω _ => ?_
    by_cases hp : fairOuterLaw.joint.pmf ω = 0
    · simp [hp]
    · obtain ⟨_, hz1, hz2⟩ := fairOuter_pmf_pos_eq hp
      rw [hz1, hz2]
      have h0 : general.d₁ (fairOuterLaw.s ω)
          (fairOuterLaw.genie₁ (fairOuterLaw.x₁ ω) (fairOuterLaw.x₂ ω)
            ((fairOuterLaw.s ω).1, fairOuterLaw.x₂ ω) ((fairOuterLaw.s ω).2, fairOuterLaw.x₁ ω)) = 0 :=
        (exact_genie (fairOuterLaw.s ω) (fairOuterLaw.x₁ ω, fairOuterLaw.x₂ ω)).1
      exact mul_eq_zero_of_right _ h0
  have hG2 : fairOuterLaw.genieDist₂ = 0 := by
    refine Finset.sum_eq_zero fun ω _ => ?_
    by_cases hp : fairOuterLaw.joint.pmf ω = 0
    · simp [hp]
    · obtain ⟨_, hz1, hz2⟩ := fairOuter_pmf_pos_eq hp
      rw [hz1, hz2]
      have h0 : general.d₂ (fairOuterLaw.s ω)
          (fairOuterLaw.genie₂ (fairOuterLaw.x₁ ω) (fairOuterLaw.x₂ ω)
            ((fairOuterLaw.s ω).1, fairOuterLaw.x₂ ω) ((fairOuterLaw.s ω).2, fairOuterLaw.x₁ ω)) = 0 :=
        (exact_genie (fairOuterLaw.s ω) (fairOuterLaw.x₁ ω, fairOuterLaw.x₂ ω)).2
      exact mul_eq_zero_of_right _ h0
  have hS1 : cmi fairOuterLaw.joint (fun ω => (fairOuterLaw.s ω, fairOuterLaw.x₂ ω))
      fairOuterLaw.z₁ (fun ω => (fairOuterLaw.x₁ ω, fairOuterLaw.q ω)) = 2 := by
    rw [cmi_unfold]
    have h1 : shannonEntropy (fairOuterLaw.joint.map (fun ω => ((fairOuterLaw.s ω, fairOuterLaw.x₂ ω), fairOuterLaw.x₁ ω, fairOuterLaw.q ω))) = 4 := by
      rw [fairOuter_H_push _ (fun t => ((t.2, t.1.2), t.1.1)) (fun p => (p.1, p.2.1))
        (by rintro ⟨a1, b1, q1⟩ ⟨a2, b2, q2⟩ h; cases h; exact Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))) (fun _ _ => rfl)]
      rw [shannonEntropy_map_inj P4 (by
        rintro ⟨⟨a1, b1⟩, s1⟩ ⟨⟨a2, b2⟩, s2⟩ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.2 h.1.2) h.1.1), hH4]
    have h2 : shannonEntropy (fairOuterLaw.joint.map (fun ω => (fairOuterLaw.z₁ ω, fairOuterLaw.x₁ ω, fairOuterLaw.q ω))) = 3 := by
      rw [fairOuter_H_push _ (fun t => ((t.2.1, t.1.2), t.1.1)) (fun p => (p.1, p.2.1))
        (by rintro ⟨a1, b1, q1⟩ ⟨a2, b2, q2⟩ h; cases h; exact Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)))
        (fun ω hp => by obtain ⟨_, hz1, _⟩ := fairOuter_pmf_pos_eq hp; simp [hz1]; rfl)]
      have hprod : P4.map (fun t => ((t.2.1, t.1.2), t.1.1)) = (fair.prod fair).prod fair := by
        apply probDist_eq_of_pmf; rintro ⟨⟨a1', x2'⟩, x1'⟩
        simp only [ProbDist.map, P4, ProbDist.prod, Fintype.sum_prod_type]
        have hsum_s : ∀ x1 x2, ∑ s1 : Bool, ∑ s2 : Bool,
            (if ((s1, x2), x1) = ((a1', x2'), x1') then
              fair.pmf x1 * fair.pmf x2 * (fair.pmf s1 * fair.pmf s2) else 0) =
            if ((a1', x2), x1) = ((a1', x2'), x1') then
              fair.pmf x1 * fair.pmf x2 * fair.pmf a1' else 0 := by
          intro x1 x2
          rw [Finset.sum_eq_single a1']
          · by_cases h : ((a1', x2), x1) = ((a1', x2'), x1')
            · simp only [h, ↓reduceIte]
              calc
                ∑ s2 : Bool, fair.pmf x1 * fair.pmf x2 * (fair.pmf a1' * fair.pmf s2)
                  = fair.pmf x1 * fair.pmf x2 * fair.pmf a1' * ∑ s2 : Bool, fair.pmf s2 := by
                    rw [mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
                _ = fair.pmf x1 * fair.pmf x2 * fair.pmf a1' := by rw [ProbDist.sum_one, mul_one]
            · simp [h]
          · intro s1 _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (mem_univ a1') h
        simp_rw [hsum_s]
        rw [Finset.sum_eq_single x1']
        · rw [Finset.sum_eq_single x2']
          · simp only [↓reduceIte]; ring
          · intro x2'' _ hne; simp [hne]
          · intro h; exact absurd (mem_univ x2') h
        · intro x1'' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (mem_univ x1') h
      rw [hprod, Bridge.shannonEntropy_prod, Bridge.shannonEntropy_prod, fair_entropy]; norm_num
    have h3 : shannonEntropy (fairOuterLaw.joint.map (fun ω => ((fairOuterLaw.s ω, fairOuterLaw.x₂ ω), fairOuterLaw.z₁ ω, fairOuterLaw.x₁ ω, fairOuterLaw.q ω))) = 4 := by
      rw [fairOuter_H_push _ (fun t => ((t.2, t.1.2), (t.2.1, t.1.2), t.1.1)) (fun p => (p.1, p.2.1, p.2.2.1))
        (by rintro ⟨a1, b1, c1, q1⟩ ⟨a2, b2, c2, q2⟩ h; cases h; exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))))
        (fun ω hp => by obtain ⟨_, hz1, _⟩ := fairOuter_pmf_pos_eq hp; simp [hz1]; rfl)]
      rw [shannonEntropy_map_inj P4 (by
        rintro ⟨⟨a1, b1⟩, s1⟩ ⟨⟨a2, b2⟩, s2⟩ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.2.2 h.1.2) h.1.1), hH4]
    have h4 : shannonEntropy (fairOuterLaw.joint.map (fun ω => (fairOuterLaw.x₁ ω, fairOuterLaw.q ω))) = 1 := by
      rw [fairOuter_H_push _ (fun t => t.1.1) (fun p => (p.1 : Bool))
        (by rintro ⟨a1, q1⟩ ⟨a2, q2⟩ h; exact Prod.ext h (Subsingleton.elim _ _)) (fun _ _ => rfl)]
      rw [hP4_map_x₁, fair_entropy]
    rw [h1, h2, h3, h4]; norm_num
  have hS2 : cmi fairOuterLaw.joint (fun ω => (fairOuterLaw.s ω, fairOuterLaw.x₁ ω))
      fairOuterLaw.z₂ (fun ω => (fairOuterLaw.x₂ ω, fairOuterLaw.q ω)) = 2 := by
    rw [cmi_unfold]
    have h1 : shannonEntropy (fairOuterLaw.joint.map (fun ω => ((fairOuterLaw.s ω, fairOuterLaw.x₁ ω), fairOuterLaw.x₂ ω, fairOuterLaw.q ω))) = 4 := by
      rw [fairOuter_H_push _ (fun t => ((t.2, t.1.1), t.1.2)) (fun p => (p.1, p.2.1))
        (by rintro ⟨a1, b1, q1⟩ ⟨a2, b2, q2⟩ h; cases h; exact Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))) (fun _ _ => rfl)]
      rw [shannonEntropy_map_inj P4 (by
        rintro ⟨⟨a1, b1⟩, s1⟩ ⟨⟨a2, b2⟩, s2⟩ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.1.2 h.2) h.1.1), hH4]
    have h2 : shannonEntropy (fairOuterLaw.joint.map (fun ω => (fairOuterLaw.z₂ ω, fairOuterLaw.x₂ ω, fairOuterLaw.q ω))) = 3 := by
      rw [fairOuter_H_push _ (fun t => ((t.2.2, t.1.1), t.1.2)) (fun p => (p.1, p.2.1))
        (by rintro ⟨a1, b1, q1⟩ ⟨a2, b2, q2⟩ h; cases h; exact Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)))
        (fun ω hp => by obtain ⟨_, _, hz2⟩ := fairOuter_pmf_pos_eq hp; simp [hz2]; rfl)]
      have hprod : P4.map (fun t => ((t.2.2, t.1.1), t.1.2)) = (fair.prod fair).prod fair := by
        apply probDist_eq_of_pmf; rintro ⟨⟨a2', x1'⟩, x2'⟩
        simp only [ProbDist.map, P4, ProbDist.prod, Fintype.sum_prod_type]
        have hsum_s : ∀ x1 x2, ∑ s1 : Bool, ∑ s2 : Bool,
            (if ((s2, x1), x2) = ((a2', x1'), x2') then
              fair.pmf x1 * fair.pmf x2 * (fair.pmf s1 * fair.pmf s2) else 0) =
            if ((a2', x1), x2) = ((a2', x1'), x2') then
              fair.pmf x1 * fair.pmf x2 * fair.pmf a2' else 0 := by
          intro x1 x2
          rw [Finset.sum_comm, Finset.sum_eq_single a2']
          · by_cases h : ((a2', x1), x2) = ((a2', x1'), x2')
            · simp only [h, ↓reduceIte]
              calc
                ∑ s1 : Bool, fair.pmf x1 * fair.pmf x2 * (fair.pmf s1 * fair.pmf a2')
                  = fair.pmf x1 * fair.pmf x2 * fair.pmf a2' * ∑ s1 : Bool, fair.pmf s1 := by
                    rw [mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
                _ = fair.pmf x1 * fair.pmf x2 * fair.pmf a2' := by rw [ProbDist.sum_one, mul_one]
            · simp [h]
          · intro s2 _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (mem_univ a2') h
        simp_rw [hsum_s]
        rw [Finset.sum_eq_single x1']
        · rw [Finset.sum_eq_single x2']
          · simp only [↓reduceIte]; ring
          · intro x2'' _ hne; simp [hne]
          · intro h; exact absurd (mem_univ x2') h
        · intro x1'' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (mem_univ x1') h
      rw [hprod, Bridge.shannonEntropy_prod, Bridge.shannonEntropy_prod, fair_entropy]; norm_num
    have h3 : shannonEntropy (fairOuterLaw.joint.map (fun ω => ((fairOuterLaw.s ω, fairOuterLaw.x₁ ω), fairOuterLaw.z₂ ω, fairOuterLaw.x₂ ω, fairOuterLaw.q ω))) = 4 := by
      rw [fairOuter_H_push _ (fun t => ((t.2, t.1.1), (t.2.2, t.1.1), t.1.2)) (fun p => (p.1, p.2.1, p.2.2.1))
        (by rintro ⟨a1, b1, c1, q1⟩ ⟨a2, b2, c2, q2⟩ h; cases h; exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))))
        (fun ω hp => by obtain ⟨_, _, hz2⟩ := fairOuter_pmf_pos_eq hp; simp [hz2]; rfl)]
      rw [shannonEntropy_map_inj P4 (by
        rintro ⟨⟨a1, b1⟩, s1⟩ ⟨⟨a2, b2⟩, s2⟩ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.1.2 h.2.2) h.1.1), hH4]
    have h4 : shannonEntropy (fairOuterLaw.joint.map (fun ω => (fairOuterLaw.x₂ ω, fairOuterLaw.q ω))) = 1 := by
      rw [fairOuter_H_push _ (fun t => t.1.2) (fun p => (p.1 : Bool))
        (by rintro ⟨a1, q1⟩ ⟨a2, q2⟩ h; exact Prod.ext h (Subsingleton.elim _ _)) (fun _ _ => rfl)]
      rw [hP4_map_x₂, fair_entropy]
    rw [h1, h2, h3, h4]; norm_num
  have hRD := rateDistortion_xor_zero_le_one
  refine ⟨⟨ha, hb, le_rfl, le_rfl, ?_, ?_, ?_, ?_, ?_, hG1.le, hG2.le⟩, ?_, ?_⟩
  · rw [hR1]; linarith
  · rw [hR2]; linarith
  · rw [hR12]; linarith
  · rw [hY]; exact hsum
  · rw [hDB]; exact cmi_nonneg _ _ _ _
  · rw [hS1]; linarith [hRD.1]
  · rw [hS2]; linarith [hRD.2]

theorem outer_subset_llloyOuterZero : outer ⊆ llloyOuterZero := by
  rintro ⟨a,b⟩ hab
  exact ⟨fairOuterLaw, fair_admits hab⟩

theorem khkcOuterZero_subset_outer : khkcOuterZero ⊆ outer := by
  rintro ⟨a,b⟩ ⟨L, _, hL⟩
  apply relaxed_subset_outer
  exact ⟨L, hL⟩

theorem llloyOuterZero_eq_outer : llloyOuterZero = outer :=
  Set.Subset.antisymm
    (Set.Subset.trans (fun _ hx => general.llloyOuter_subset_khkcRelaxed hx) relaxed_subset_outer)
    outer_subset_llloyOuterZero

theorem khkcOuterZero_eq_outer : khkcOuterZero = outer := by
  refine Set.Subset.antisymm khkcOuterZero_subset_outer ?_
  rintro ⟨a,b⟩ hab
  exact ⟨fairOuterLaw, by decide, (fair_admits hab).1⟩

/-- Theorem 3(a), outer part (LLLOY): (1/2, 1/2, 0, 0) lies in O_LLLOY and the maximum
zero-distortion sum rate in O_LLLOY is 1. -/
theorem llloyOuter_max :
    (1 / 2, 1 / 2, 0, 0) ∈ general.llloyOuter ∧
    IsGreatest { r : ℝ | ∃ a b, (a, b, 0, 0) ∈ general.llloyOuter ∧ r = a + b } 1 := by
  have hhalf : (1 / 2, 1 / 2) ∈ llloyOuterZero := by
    rw [llloyOuterZero_eq_outer, outer_triangle]; norm_num
  refine ⟨hhalf, ⟨1 / 2, 1 / 2, hhalf, by norm_num⟩, ?_⟩
  rintro _ ⟨a, b, hab, rfl⟩
  have h : (a, b) ∈ outer := llloyOuterZero_eq_outer ▸ hab
  exact ((outer_triangle a b).mp h).2.2

/-- Theorem 3(a), outer part (KHKC): (1/2, 1/2, 0, 0) lies in O_KHKC and the maximum
zero-distortion sum rate in O_KHKC is 1. -/
theorem khkcOuter_max :
    (1 / 2, 1 / 2, 0, 0) ∈ general.khkcOuter ∧
    IsGreatest { r : ℝ | ∃ a b, (a, b, 0, 0) ∈ general.khkcOuter ∧ r = a + b } 1 := by
  have hhalf : (1 / 2, 1 / 2) ∈ khkcOuterZero := by
    rw [khkcOuterZero_eq_outer, outer_triangle]; norm_num
  refine ⟨hhalf, ⟨1 / 2, 1 / 2, hhalf, by norm_num⟩, ?_⟩
  rintro _ ⟨a, b, hab, rfl⟩
  have h : (a, b) ∈ outer := khkcOuterZero_eq_outer ▸ hab
  exact ((outer_triangle a b).mp h).2.2

end Xor

open Lean in
run_cmd do
  for n in #[``GeneralChannel.rateDistortion, ``GeneralChannel.khkcOuter,
      ``GeneralChannel.llloyOuter, ``GeneralChannel.llloyOuter_subset_khkcRelaxed,
      ``Xor.llloyOuterZero_eq_outer, ``Xor.khkcOuterZero_eq_outer,
      ``Xor.llloyOuter_max, ``Xor.khkcOuter_max] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
