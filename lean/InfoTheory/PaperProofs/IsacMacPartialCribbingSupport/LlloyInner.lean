import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Adaptive
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.EntropyChain
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Known.Operational EntropyChain Strategy Xor Packing
open scoped Classical

namespace GeneralChannel

/-- A joint distribution and pair of deterministic estimators in the inner bound of
Liu et al. (2025, Thm. 1, eqs. (7), (9)-(12)) evaluated on the k-use causal-strategy
superchannel W^(k) of a general finite-alphabet two-user ISAC MAC with receiver CSI. -/
structure LlloyLaw (C : GeneralChannel) (k : ℕ) where
  nU : ℕ
  nU₁ : ℕ
  nU₂ : ℕ
  nV₁c : ℕ
  nV₁p : ℕ
  nV₂c : ℕ
  nV₂p : ℕ
  pU : ProbDist (Fin nU)
  pU₁ : Fin nU → ProbDist (Fin nU₁)
  pU₂ : Fin nU → ProbDist (Fin nU₂)
  pK₁ : Fin nU × Fin nU₁ → ProbDist (Strat C.Z₁ C.X₁ k)
  pK₂ : Fin nU × Fin nU₂ → ProbDist (Strat C.Z₂ C.X₂ k)
  pV₁ : Fin nU × Fin nU₁ × Fin nU₂ × Strat C.Z₁ C.X₁ k × (Fin k → C.Z₁) →
    ProbDist (Fin nV₁c × Fin nV₁p)
  pV₂ : Fin nU × Fin nU₁ × Fin nU₂ × Strat C.Z₂ C.X₂ k × (Fin k → C.Z₂) →
    ProbDist (Fin nV₂c × Fin nV₂p)
  est₁ : Strat C.Z₁ C.X₁ k → Fin nU₂ → (Fin k → C.Z₁) → Fin nV₂c → (Fin k → C.S₁)
  est₂ : Strat C.Z₂ C.X₂ k → Fin nU₁ → (Fin k → C.Z₂) → Fin nV₁c → (Fin k → C.S₂)

namespace LlloyLaw
variable {C : GeneralChannel} {k : ℕ} (L : LlloyLaw C k)

abbrev Sample (L : LlloyLaw C k) :=
  Fin L.nU × Fin L.nU₁ × Fin L.nU₂ ×
  Strat C.Z₁ C.X₁ k × Strat C.Z₂ C.X₂ k ×
  Traj C k ×
  (Fin L.nV₁c × Fin L.nV₁p) × (Fin L.nV₂c × Fin L.nV₂p)

def u (ω : L.Sample) : Fin L.nU := ω.1
def u₁ (ω : L.Sample) : Fin L.nU₁ := ω.2.1
def u₂ (ω : L.Sample) : Fin L.nU₂ := ω.2.2.1
def k₁ (ω : L.Sample) : Strat C.Z₁ C.X₁ k := ω.2.2.2.1
def k₂ (ω : L.Sample) : Strat C.Z₂ C.X₂ k := ω.2.2.2.2.1
def traj (ω : L.Sample) : Traj C k := ω.2.2.2.2.2.1
def s (ω : L.Sample) : Fin k → C.S := (L.traj ω).1
def y (ω : L.Sample) : Fin k → C.Y := (L.traj ω).2.1
def z₁ (ω : L.Sample) : Fin k → C.Z₁ := (L.traj ω).2.2.1
def z₂ (ω : L.Sample) : Fin k → C.Z₂ := (L.traj ω).2.2.2
def yCSI (ω : L.Sample) : (Fin k → C.Y) × (Fin k → C.S) := (L.y ω, L.s ω)
def v₁c (ω : L.Sample) : Fin L.nV₁c := ω.2.2.2.2.2.2.1.1
def v₁p (ω : L.Sample) : Fin L.nV₁p := ω.2.2.2.2.2.2.1.2
def v₂c (ω : L.Sample) : Fin L.nV₂c := ω.2.2.2.2.2.2.2.1
def v₂p (ω : L.Sample) : Fin L.nV₂p := ω.2.2.2.2.2.2.2.2
def f₀ (ω : L.Sample) : Fin L.nU × Fin L.nU₁ × Fin L.nU₂ := (L.u ω, L.u₁ ω, L.u₂ ω)

/-- Joint distribution (9) of Liu et al. (2025) on W^(k). -/
def joint : ProbDist L.Sample where
  pmf ω :=
    L.pU.pmf (L.u ω) *
    (L.pU₁ (L.u ω)).pmf (L.u₁ ω) *
    (L.pU₂ (L.u ω)).pmf (L.u₂ ω) *
    (L.pK₁ (L.u ω, L.u₁ ω)).pmf (L.k₁ ω) *
    (L.pK₂ (L.u ω, L.u₂ ω)).pmf (L.k₂ ω) *
    (C.trajDist (L.k₁ ω) (L.k₂ ω)).pmf (L.traj ω) *
    (L.pV₁ (L.u ω, L.u₁ ω, L.u₂ ω, L.k₁ ω, L.z₁ ω)).pmf (L.v₁c ω, L.v₁p ω) *
    (L.pV₂ (L.u ω, L.u₁ ω, L.u₂ ω, L.k₂ ω, L.z₂ ω)).pmf (L.v₂c ω, L.v₂p ω)
  nonneg ω := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (L.pU.nonneg _) ((L.pU₁ _).nonneg _)) ((L.pU₂ _).nonneg _)) ((L.pK₁ _).nonneg _))
      ((L.pK₂ _).nonneg _)) ((C.trajDist _ _).nonneg _)) ((L.pV₁ _).nonneg _)) ((L.pV₂ _).nonneg _)
  sum_one := by
    dsimp only [Sample, u, u₁, u₂, k₁, k₂, traj, z₁, z₂, v₁c, v₁p, v₂c, v₂p]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (α₁ := Fin L.nU₁), Fintype.sum_prod_type (α₁ := Fin L.nU₂),
      Fintype.sum_prod_type (α₁ := Strat C.Z₁ C.X₁ k), Fintype.sum_prod_type (α₁ := Strat C.Z₂ C.X₂ k),
      Fintype.sum_prod_type (α₁ := Traj C k), Fintype.sum_prod_type (α₁ := Fin L.nV₁c × Fin L.nV₁p)]
    simp only [Prod.mk.eta, ← mul_sum, ProbDist.sum_one, mul_one]

/-- The six net information terms (11a)-(11d) and two expected distortions (12). -/
def tests : Tests where
  crib₁ :=
    cmi L.joint L.u₁ L.z₂ (fun ω => (L.u ω, L.u₂ ω, L.k₂ ω)) -
    cmi L.joint L.v₁c (fun ω => (L.k₁ ω, L.z₁ ω)) (fun ω => (L.f₀ ω, L.k₂ ω, L.z₂ ω))
  crib₂ :=
    cmi L.joint L.u₂ L.z₁ (fun ω => (L.u ω, L.u₁ ω, L.k₁ ω)) -
    cmi L.joint L.v₂c (fun ω => (L.k₂ ω, L.z₂ ω)) (fun ω => (L.f₀ ω, L.k₁ ω, L.z₁ ω))
  own₁ :=
    cmi L.joint L.k₁ (fun ω => (L.k₂ ω, L.yCSI ω, L.v₁c ω, L.v₂c ω, L.v₂p ω)) L.f₀ -
    cmi L.joint L.v₁p L.z₁ (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω, L.yCSI ω, L.v₁c ω, L.v₂c ω, L.v₂p ω))
  own₂ :=
    cmi L.joint L.k₂ (fun ω => (L.k₁ ω, L.yCSI ω, L.v₁c ω, L.v₂c ω, L.v₁p ω)) L.f₀ -
    cmi L.joint L.v₂p L.z₂ (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω, L.yCSI ω, L.v₁c ω, L.v₂c ω, L.v₁p ω))
  both :=
    cmi L.joint (fun ω => (L.k₁ ω, L.k₂ ω)) (fun ω => (L.yCSI ω, L.v₁c ω, L.v₂c ω)) L.f₀ -
    cmi L.joint L.v₁p L.z₁ (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω, L.yCSI ω, L.v₁c ω, L.v₂c ω)) -
    cmi L.joint L.v₂p L.z₂ (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω, L.yCSI ω, L.v₁c ω, L.v₂c ω, L.v₁p ω))
  outputRoom :=
    mi L.joint (fun ω => (L.k₁ ω, L.k₂ ω)) L.yCSI -
    cmi L.joint L.v₁c L.z₁ (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω, L.yCSI ω)) -
    cmi L.joint L.v₂c L.z₂ (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω, L.yCSI ω, L.v₁c ω)) -
    cmi L.joint L.v₁p L.z₁ (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω, L.yCSI ω, L.v₁c ω, L.v₂c ω)) -
    cmi L.joint L.v₂p L.z₂ (fun ω => (L.f₀ ω, L.k₁ ω, L.k₂ ω, L.yCSI ω, L.v₁c ω, L.v₂c ω, L.v₁p ω))
  loss₁ :=
    ∑ ω : L.Sample, L.joint.pmf ω *
      ((∑ i : Fin k, C.d₁ (L.s ω i) (L.est₁ (L.k₁ ω) (L.u₂ ω) (L.z₁ ω) (L.v₂c ω) i)) / (k : ℝ))
  loss₂ :=
    ∑ ω : L.Sample, L.joint.pmf ω *
      ((∑ i : Fin k, C.d₂ (L.s ω i) (L.est₂ (L.k₂ ω) (L.u₁ ω) (L.z₂ ω) (L.v₁c ω) i)) / (k : ℝ))

/-- Constant-auxiliary LLLOY law realizing independent inputs (p, q) and local estimators (a, b). -/
def plain (C : GeneralChannel) (k : ℕ)
    (p : ProbDist (C.experiment k).K) (q : ProbDist (C.experiment k).L)
    (a : (C.experiment k).K → (C.experiment k).A)
    (b : (C.experiment k).L → (C.experiment k).B) : LlloyLaw C k where
  nU := 1
  nU₁ := 1
  nU₂ := 1
  nV₁c := 1
  nV₁p := 1
  nV₂c := 1
  nV₂p := 1
  pU := ProbDist.uniform
  pU₁ := fun _ => ProbDist.uniform
  pU₂ := fun _ => ProbDist.uniform
  pK₁ := fun _ => p
  pK₂ := fun _ => q
  pV₁ := fun _ => ProbDist.uniform
  pV₂ := fun _ => ProbDist.uniform
  est₁ := fun k₁ _ z₁ _ => a k₁ z₁
  est₂ := fun k₂ _ z₂ _ => b k₂ z₂

private theorem fin1_eq_zero (x : Fin 1) : x = 0 := Subsingleton.elim x 0

private theorem tests_eq_of_fields {a b : Tests}
    (h1 : a.crib₁ = b.crib₁) (h2 : a.crib₂ = b.crib₂)
    (h3 : a.own₁ = b.own₁) (h4 : a.own₂ = b.own₂)
    (h5 : a.both = b.both) (h6 : a.outputRoom = b.outputRoom)
    (h7 : a.loss₁ = b.loss₁) (h8 : a.loss₂ = b.loss₂) : a = b := by
  cases a; cases b
  simp only at h1 h2 h3 h4 h5 h6 h7 h8
  simp [h1, h2, h3, h4, h5, h6, h7, h8]

theorem plain_joint_map_kty (C : GeneralChannel) (k : ℕ)
    (p : ProbDist (C.experiment k).K) (q : ProbDist (C.experiment k).L)
    (a : (C.experiment k).K → (C.experiment k).A)
    (b : (C.experiment k).L → (C.experiment k).B) :
    (plain C k p q a b).joint.map (fun ω => ((plain C k p q a b).k₁ ω, (plain C k p q a b).k₂ ω,
      (plain C k p q a b).yCSI ω)) =
    (join (p.prod q) (C.experiment k).W).map (fun xy => (xy.1.1, xy.1.2, xy.2)) := by
  apply probDist_eq_of_pmf
  rintro ⟨k₁', k₂', y'⟩
  have hunif : ∀ x : Fin 1, (ProbDist.uniform : ProbDist (Fin 1)).pmf x = 1 := by
    intro x; simp [ProbDist.uniform]
  have hunif2 : ∀ x : Fin 1 × Fin 1, (ProbDist.uniform : ProbDist (Fin 1 × Fin 1)).pmf x = 1 := by
    intro x; simp [ProbDist.uniform]
  have : Subsingleton (Fin (plain C k p q a b).nU) := by dsimp [plain]; infer_instance
  have : Subsingleton (Fin (plain C k p q a b).nU₁) := by dsimp [plain]; infer_instance
  have : Subsingleton (Fin (plain C k p q a b).nU₂) := by dsimp [plain]; infer_instance
  have : Subsingleton (Fin (plain C k p q a b).nV₁c × Fin (plain C k p q a b).nV₁p) := by dsimp [plain]; infer_instance
  have : Subsingleton (Fin (plain C k p q a b).nV₂c × Fin (plain C k p q a b).nV₂p) := by dsimp [plain]; infer_instance
  let p' : ProbDist (Strat C.Z₁ C.X₁ k) := p
  let q' : ProbDist (Strat C.Z₂ C.X₂ k) := q
  have hLHS : ((plain C k p q a b).joint.map (fun ω => ((plain C k p q a b).k₁ ω, (plain C k p q a b).k₂ ω,
      (plain C k p q a b).yCSI ω))).pmf (k₁', k₂', y') =
      ∑ t : Traj C k, if (t.2.1, t.1) = y' then
        p'.pmf k₁' * q'.pmf k₂' * (C.trajDist k₁' k₂').pmf t else 0 := by
    simp only [ProbDist.map]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (α₁ := Fin (plain C k p q a b).nU₁),
      Fintype.sum_prod_type (α₁ := Fin (plain C k p q a b).nU₂),
      Fintype.sum_prod_type (α₁ := Strat C.Z₁ C.X₁ k),
      Fintype.sum_prod_type (α₁ := Strat C.Z₂ C.X₂ k),
      Fintype.sum_prod_type (α₁ := Traj C k),
      Fintype.sum_prod_type (α₁ := Fin (plain C k p q a b).nV₁c × Fin (plain C k p q a b).nV₁p)]
    have hss : ∀ {α : Type} [Fintype α] [Subsingleton α] (a : α) (f : α → ℝ),
        (∑ x : α, f x) = f a := fun a _ =>
      Finset.sum_eq_single a (fun x _ h => absurd (Subsingleton.elim x a) h) (fun h => absurd (mem_univ a) h)
    rw [hss (α := Fin (plain C k p q a b).nU) (0 : Fin 1),
      hss (α := Fin (plain C k p q a b).nU₁) (0 : Fin 1),
      hss (α := Fin (plain C k p q a b).nU₂) (0 : Fin 1)]
    simp_rw [hss (α := Fin (plain C k p q a b).nV₁c × Fin (plain C k p q a b).nV₁p) ((0 : Fin 1), (0 : Fin 1)),
      hss (α := Fin (plain C k p q a b).nV₂c × Fin (plain C k p q a b).nV₂p) ((0 : Fin 1), (0 : Fin 1))]
    simp only [plain, joint, u, u₁, u₂, k₁, k₂, traj, yCSI, y, s, z₁, z₂,
      v₁c, v₁p, v₂c, v₂p, hunif, hunif2, one_mul, mul_one, p', q']
    rw [Finset.sum_eq_single k₁']
    · rw [Finset.sum_eq_single k₂']
      · refine Finset.sum_congr rfl fun t _ => by simp
      · intro k₂a _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (mem_univ k₂') h
    · intro k₁a _ hne; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (mem_univ k₁') h
  have hRHS : ((join (p.prod q) (C.experiment k).W).map (fun xy => (xy.1.1, xy.1.2, xy.2))).pmf
      ((k₁' : (C.experiment k).K), (k₂' : (C.experiment k).L), (y' : (C.experiment k).Y)) =
      ∑ t : Traj C k, if (t.2.1, t.1) = y' then
        p'.pmf k₁' * q'.pmf k₂' * (C.trajDist k₁' k₂').pmf t else 0 := by
    let k₁e : (C.experiment k).K := k₁'
    let k₂e : (C.experiment k).L := k₂'
    let ye : (C.experiment k).Y := y'
    change ((join (p.prod q) (C.experiment k).W).map (fun xy => (xy.1.1, xy.1.2, xy.2))).pmf (k₁e, k₂e, ye) = _
    simp only [ProbDist.map, join, ProbDist.prod]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (α₁ := (C.experiment k).K)]
    rw [Finset.sum_eq_single k₁e]
    · rw [Finset.sum_eq_single k₂e]
      · rw [Finset.sum_eq_single ye]
        · simp only [↓reduceIte, experiment, ProbDist.map, mul_sum, p', q', k₁e, k₂e, ye]
          refine Finset.sum_congr rfl fun t _ => by split <;> ring
        · intro y'' _ hne; simp [hne]
        · intro h; exact absurd (mem_univ ye) h
      · intro k₂a _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (mem_univ k₂e) h
    · intro k₁a _ hne; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (mem_univ k₁e) h
  exact hLHS.trans hRHS.symm

private theorem cmi_subsingleton_left {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [Subsingleton α] (P : ProbDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    cmi P X Y Z = 0 := by
  by_cases h : Nonempty Ω
  · obtain ⟨ω₀⟩ := h
    have hX : X = fun _ => X ω₀ := funext fun ω => Subsingleton.elim (X ω) (X ω₀)
    rw [hX, cmi_const_left]
  · exfalso
    have : IsEmpty Ω := not_nonempty_iff.mp h
    have h1 := P.sum_one
    simp at h1

private theorem cmi_subsingleton_cond {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [Subsingleton γ] (P : ProbDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    cmi P X Y Z = mi P X Y := by
  by_cases h : Nonempty Ω
  · obtain ⟨ω₀⟩ := h
    have hZ : Z = fun _ => Z ω₀ := funext fun ω => Subsingleton.elim (Z ω) (Z ω₀)
    rw [hZ, cmi_const_cond]
  · exfalso
    have : IsEmpty Ω := not_nonempty_iff.mp h
    have h1 := P.sum_one
    simp at h1

private theorem shannonEntropy_map_pair_subsingleton {Ω α β : Type} [Fintype Ω] [Fintype α] [Fintype β]
    [Subsingleton β] (P : ProbDist Ω) (X : Ω → α) (Y : Ω → β) :
    shannonEntropy (P.map (fun ω => (X ω, Y ω))) = shannonEntropy (P.map X) := by
  by_cases h : Nonempty Ω
  · obtain ⟨ω₀⟩ := h
    have hY : (fun ω => (X ω, Y ω)) = (fun a => (a, Y ω₀)) ∘ X :=
      funext fun ω => Prod.ext rfl (Subsingleton.elim _ _)
    rw [hY, shannonEntropy_map_comp_inj _ _ (fun _ _ h => (Prod.mk.inj h).1)]
  · exfalso
    have : IsEmpty Ω := not_nonempty_iff.mp h
    have h1 := P.sum_one
    simp at h1

theorem plain_tests (C : GeneralChannel) (k : ℕ)
    (p : ProbDist (C.experiment k).K) (q : ProbDist (C.experiment k).L)
    (a : (C.experiment k).K → (C.experiment k).A)
    (b : (C.experiment k).L → (C.experiment k).B) :
    (plain C k p q a b).tests = (C.experiment k).plain p q a b := by
  let J := join (p.prod q) (C.experiment k).W
  have hmap := plain_joint_map_kty C k p q a b
  have hE : ∀ {α : Type} [Fintype α]
      (f : Strat C.Z₁ C.X₁ k × Strat C.Z₂ C.X₂ k × ((Fin k → C.Y) × (Fin k → C.S)) → α),
      (plain C k p q a b).joint.map (fun ω => f ((plain C k p q a b).k₁ ω, (plain C k p q a b).k₂ ω,
        (plain C k p q a b).yCSI ω)) =
      J.map (fun xy => f (xy.1.1, xy.1.2, xy.2)) := by
    intro α _ f
    have h1 : (plain C k p q a b).joint.map (f ∘ fun ω => ((plain C k p q a b).k₁ ω, (plain C k p q a b).k₂ ω,
        (plain C k p q a b).yCSI ω)) =
        ((plain C k p q a b).joint.map (fun ω => ((plain C k p q a b).k₁ ω, (plain C k p q a b).k₂ ω,
        (plain C k p q a b).yCSI ω))).map f := (map_comp _ _ _).symm
    have h2 : J.map (f ∘ fun xy => (xy.1.1, xy.1.2, xy.2)) =
        (J.map (fun xy => (xy.1.1, xy.1.2, xy.2))).map f := (map_comp _ _ _).symm
    exact h1.trans (congrArg (ProbDist.map f) hmap |>.trans h2.symm)
  have hcrib₁ : (plain C k p q a b).tests.crib₁ = 0 := by
    dsimp only [tests]
    have : Subsingleton (Fin (plain C k p q a b).nU₁) := by dsimp [plain]; infer_instance
    have : Subsingleton (Fin (plain C k p q a b).nV₁c) := by dsimp [plain]; infer_instance
    rw [cmi_subsingleton_left _ (plain C k p q a b).u₁,
      cmi_subsingleton_left _ (plain C k p q a b).v₁c, sub_zero]
  have hcrib₂ : (plain C k p q a b).tests.crib₂ = 0 := by
    dsimp only [tests]
    have : Subsingleton (Fin (plain C k p q a b).nU₂) := by dsimp [plain]; infer_instance
    have : Subsingleton (Fin (plain C k p q a b).nV₂c) := by dsimp [plain]; infer_instance
    rw [cmi_subsingleton_left _ (plain C k p q a b).u₂,
      cmi_subsingleton_left _ (plain C k p q a b).v₂c, sub_zero]
  have hmi_both : mi (plain C k p q a b).joint
      (fun ω => ((plain C k p q a b).k₁ ω, (plain C k p q a b).k₂ ω)) (plain C k p q a b).yCSI =
      gain (p.prod q) (C.experiment k).W (fun _ => ()) := by
    rw [gain_eq_cmi, cmi_subsingleton_cond]
    simp only [mi]
    have h1 : (plain C k p q a b).joint.map (fun ω => (((plain C k p q a b).k₁ ω, (plain C k p q a b).k₂ ω),
        (plain C k p q a b).yCSI ω)) = J := by
      have := hE (fun t => ((t.1, t.2.1), t.2.2))
      have hid : J.map (fun xy => ((xy.1.1, xy.1.2), xy.2)) = J := by
        apply probDist_eq_of_pmf; intro xy; simp [ProbDist.map]
      exact this.trans hid
    have h2 : J.map (fun xy => (xy.1, xy.2)) = J := by
      apply probDist_eq_of_pmf; intro xy; simp [ProbDist.map]
    rw [h1, h2]
    rfl
  have hown₁ : (plain C k p q a b).tests.own₁ = gain (p.prod q) (C.experiment k).W Prod.snd := by
    dsimp only [tests]
    have : Subsingleton (Fin (plain C k p q a b).nV₁p) := by dsimp [plain]; infer_instance
    have : Subsingleton (Fin (plain C k p q a b).nU × Fin (plain C k p q a b).nU₁ × Fin (plain C k p q a b).nU₂) := by
      dsimp [plain]; infer_instance
    rw [cmi_subsingleton_left _ (plain C k p q a b).v₁p, sub_zero,
      cmi_subsingleton_cond _ _ _ (plain C k p q a b).f₀, gain_eq_cmi]
    rw [mi_unfold, cmi_unfold]
    have hA : shannonEntropy ((plain C k p q a b).joint.map (plain C k p q a b).k₁) = shannonEntropy p := by
      have := hE (fun t => t.1)
      have hp : J.map (fun xy => xy.1.1) = p := by
        apply probDist_eq_of_pmf; intro k₁'
        simp only [ProbDist.map, J, join, ProbDist.prod, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single k₁']
        · simp only [↓reduceIte, ← mul_sum, ProbDist.sum_one, mul_one]
        · intro k₁a _ hne
          refine Finset.sum_eq_zero fun k₂a _ => Finset.sum_eq_zero fun y' _ => by simp [hne]
        · intro h; exact absurd (mem_univ k₁') h
      rw [this]; exact congrArg shannonEntropy hp
    have hB : shannonEntropy ((plain C k p q a b).joint.map (fun ω => ((plain C k p q a b).k₂ ω, (plain C k p q a b).yCSI ω,
        (plain C k p q a b).v₁c ω, (plain C k p q a b).v₂c ω, (plain C k p q a b).v₂p ω))) =
        shannonEntropy (J.map (fun xy => (xy.2, xy.1.2))) := by
      have : Subsingleton (Fin (plain C k p q a b).nV₁c × Fin (plain C k p q a b).nV₂c × Fin (plain C k p q a b).nV₂p) := by
        dsimp [plain]; infer_instance
      have heq : (fun ω => ((plain C k p q a b).k₂ ω, (plain C k p q a b).yCSI ω,
          (plain C k p q a b).v₁c ω, (plain C k p q a b).v₂c ω, (plain C k p q a b).v₂p ω)) =
          (fun p => (p.1.2, p.1.1, p.2)) ∘ (fun ω => (((plain C k p q a b).yCSI ω, (plain C k p q a b).k₂ ω),
            ((plain C k p q a b).v₁c ω, (plain C k p q a b).v₂c ω, (plain C k p q a b).v₂p ω))) := rfl
      rw [heq, shannonEntropy_map_comp_inj _ _ (fun x y h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext (Prod.ext h.2.1 h.1) h.2.2),
        shannonEntropy_map_pair_subsingleton, hE (fun t => (t.2.2, t.2.1))]
      rfl
    have hC : shannonEntropy ((plain C k p q a b).joint.map (fun ω => ((plain C k p q a b).k₁ ω, (plain C k p q a b).k₂ ω,
        (plain C k p q a b).yCSI ω, (plain C k p q a b).v₁c ω, (plain C k p q a b).v₂c ω, (plain C k p q a b).v₂p ω))) =
        shannonEntropy (J.map (fun xy => (xy.1, xy.2, xy.1.2))) := by
      have : Subsingleton (Fin (plain C k p q a b).nV₁c × Fin (plain C k p q a b).nV₂c × Fin (plain C k p q a b).nV₂p) := by
        dsimp [plain]; infer_instance
      have heq : (fun ω => ((plain C k p q a b).k₁ ω, (plain C k p q a b).k₂ ω, (plain C k p q a b).yCSI ω,
          (plain C k p q a b).v₁c ω, (plain C k p q a b).v₂c ω, (plain C k p q a b).v₂p ω)) =
          (fun p => (p.1.1, p.1.2.1, p.1.2.2, p.2)) ∘ (fun ω => (((plain C k p q a b).k₁ ω, (plain C k p q a b).k₂ ω,
            (plain C k p q a b).yCSI ω), ((plain C k p q a b).v₁c ω, (plain C k p q a b).v₂c ω, (plain C k p q a b).v₂p ω))) := rfl
      rw [heq, shannonEntropy_map_comp_inj _ _ (fun x y h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext (Prod.ext h.1 (Prod.ext h.2.1 h.2.2.1)) h.2.2.2),
        shannonEntropy_map_pair_subsingleton]
      have hinj : Function.Injective (fun t : Strat C.Z₁ C.X₁ k × Strat C.Z₂ C.X₂ k × ((Fin k → C.Y) × (Fin k → C.S)) =>
          ((t.1, t.2.1), t.2.2, t.2.1)) := by
        rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2.1)
      rw [← shannonEntropy_map_inj _ hinj, map_comp]
      exact congrArg shannonEntropy (hE (fun t => ((t.1, t.2.1), t.2.2, t.2.1)))
    have hD1 : shannonEntropy (J.map (fun xy => (xy.1, xy.1.2))) = shannonEntropy p + shannonEntropy q := by
      have h1 : J.map (fun xy => (xy.1, xy.1.2)) = (p.prod q).map (fun x => (x, x.2)) := by
        apply probDist_eq_of_pmf; rintro ⟨x, x₂⟩
        simp only [ProbDist.map, J, join, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k₁' _ => Finset.sum_congr rfl fun k₂' _ => ?_
        split_ifs
        · simp [← mul_sum, ProbDist.sum_one]
        · simp
      rw [h1, shannonEntropy_map_inj _ (fun _ _ h => (Prod.mk.inj h).1), Bridge.shannonEntropy_prod]
    have hD2 : shannonEntropy (J.map (Prod.snd ∘ Prod.fst)) = shannonEntropy q := by
      have h1 : J.map (Prod.snd ∘ Prod.fst) = q := by
        apply probDist_eq_of_pmf; intro k₂'
        simp only [ProbDist.map, Function.comp_apply, J, join, ProbDist.prod, Fintype.sum_prod_type]
        have : ∀ k₁a, ∑ k₂a, ∑ y', (if k₂a = k₂' then p.pmf k₁a * q.pmf k₂a * ((C.experiment k).W (k₁a, k₂a)).pmf y' else 0) =
            p.pmf k₁a * q.pmf k₂' := by
          intro k₁a
          rw [Finset.sum_eq_single k₂']
          · simp only [↓reduceIte, ← mul_sum, ProbDist.sum_one, mul_one]
          · intro k₂a _ hne; refine Finset.sum_eq_zero fun y' _ => by simp [hne]
          · intro h; exact absurd (mem_univ k₂') h
        simp_rw [this, ← sum_mul, ProbDist.sum_one, one_mul]
      rw [h1]
    rw [hA, hB, hC, hD2]
    simp only [Function.comp_apply]
    rw [hD1]; ring
  have hown₂ : (plain C k p q a b).tests.own₂ = gain (p.prod q) (C.experiment k).W Prod.fst := by
    dsimp only [tests]
    have : Subsingleton (Fin (plain C k p q a b).nV₂p) := by dsimp [plain]; infer_instance
    have : Subsingleton (Fin (plain C k p q a b).nU × Fin (plain C k p q a b).nU₁ × Fin (plain C k p q a b).nU₂) := by
      dsimp [plain]; infer_instance
    rw [cmi_subsingleton_left _ (plain C k p q a b).v₂p, sub_zero,
      cmi_subsingleton_cond _ _ _ (plain C k p q a b).f₀, gain_eq_cmi]
    rw [mi_unfold, cmi_unfold]
    have hA : shannonEntropy ((plain C k p q a b).joint.map (plain C k p q a b).k₂) = shannonEntropy q := by
      have := hE (fun t => t.2.1)
      have hq : J.map (fun xy => xy.1.2) = q := by
        apply probDist_eq_of_pmf; intro k₂'
        simp only [ProbDist.map, J, join, ProbDist.prod, Fintype.sum_prod_type]
        have : ∀ k₁a, ∑ k₂a, ∑ y', (if k₂a = k₂' then p.pmf k₁a * q.pmf k₂a * ((C.experiment k).W (k₁a, k₂a)).pmf y' else 0) =
            p.pmf k₁a * q.pmf k₂' := by
          intro k₁a
          rw [Finset.sum_eq_single k₂']
          · simp only [↓reduceIte, ← mul_sum, ProbDist.sum_one, mul_one]
          · intro k₂a _ hne; refine Finset.sum_eq_zero fun y' _ => by simp [hne]
          · intro h; exact absurd (mem_univ k₂') h
        simp_rw [this, ← sum_mul, ProbDist.sum_one, one_mul]
      rw [this]; exact congrArg shannonEntropy hq
    have hB : shannonEntropy ((plain C k p q a b).joint.map (fun ω => ((plain C k p q a b).k₁ ω, (plain C k p q a b).yCSI ω,
        (plain C k p q a b).v₁c ω, (plain C k p q a b).v₂c ω, (plain C k p q a b).v₁p ω))) =
        shannonEntropy (J.map (fun xy => (xy.2, xy.1.1))) := by
      have : Subsingleton (Fin (plain C k p q a b).nV₁c × Fin (plain C k p q a b).nV₂c × Fin (plain C k p q a b).nV₁p) := by
        dsimp [plain]; infer_instance
      have heq : (fun ω => ((plain C k p q a b).k₁ ω, (plain C k p q a b).yCSI ω,
          (plain C k p q a b).v₁c ω, (plain C k p q a b).v₂c ω, (plain C k p q a b).v₁p ω)) =
          (fun p => (p.1.2, p.1.1, p.2)) ∘ (fun ω => (((plain C k p q a b).yCSI ω, (plain C k p q a b).k₁ ω),
            ((plain C k p q a b).v₁c ω, (plain C k p q a b).v₂c ω, (plain C k p q a b).v₁p ω))) := rfl
      rw [heq, shannonEntropy_map_comp_inj _ _ (fun x y h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext (Prod.ext h.2.1 h.1) h.2.2),
        shannonEntropy_map_pair_subsingleton, hE (fun t => (t.2.2, t.1))]
      rfl
    have hC : shannonEntropy ((plain C k p q a b).joint.map (fun ω => ((plain C k p q a b).k₂ ω, (plain C k p q a b).k₁ ω,
        (plain C k p q a b).yCSI ω, (plain C k p q a b).v₁c ω, (plain C k p q a b).v₂c ω, (plain C k p q a b).v₁p ω))) =
        shannonEntropy (J.map (fun xy => (xy.1, xy.2, xy.1.1))) := by
      have : Subsingleton (Fin (plain C k p q a b).nV₁c × Fin (plain C k p q a b).nV₂c × Fin (plain C k p q a b).nV₁p) := by
        dsimp [plain]; infer_instance
      have heq : (fun ω => ((plain C k p q a b).k₂ ω, (plain C k p q a b).k₁ ω, (plain C k p q a b).yCSI ω,
          (plain C k p q a b).v₁c ω, (plain C k p q a b).v₂c ω, (plain C k p q a b).v₁p ω)) =
          (fun p => (p.1.2.1, p.1.1, p.1.2.2, p.2)) ∘ (fun ω => (((plain C k p q a b).k₁ ω, (plain C k p q a b).k₂ ω,
            (plain C k p q a b).yCSI ω), ((plain C k p q a b).v₁c ω, (plain C k p q a b).v₂c ω, (plain C k p q a b).v₁p ω))) := rfl
      rw [heq, shannonEntropy_map_comp_inj _ _ (fun x y h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext (Prod.ext h.2.1 (Prod.ext h.1 h.2.2.1)) h.2.2.2),
        shannonEntropy_map_pair_subsingleton]
      have hinj : Function.Injective (fun t : Strat C.Z₁ C.X₁ k × Strat C.Z₂ C.X₂ k × ((Fin k → C.Y) × (Fin k → C.S)) =>
          ((t.1, t.2.1), t.2.2, t.1)) := by
        rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2.1)
      rw [← shannonEntropy_map_inj _ hinj, map_comp]
      exact congrArg shannonEntropy (hE (fun t => ((t.1, t.2.1), t.2.2, t.1)))
    have hD1 : shannonEntropy (J.map (fun xy => (xy.1, xy.1.1))) = shannonEntropy p + shannonEntropy q := by
      have h1 : J.map (fun xy => (xy.1, xy.1.1)) = (p.prod q).map (fun x => (x, x.1)) := by
        apply probDist_eq_of_pmf; rintro ⟨x, x₁⟩
        simp only [ProbDist.map, J, join, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k₁' _ => Finset.sum_congr rfl fun k₂' _ => ?_
        split_ifs
        · simp [← mul_sum, ProbDist.sum_one]
        · simp
      rw [h1, shannonEntropy_map_inj _ (fun _ _ h => (Prod.mk.inj h).1), Bridge.shannonEntropy_prod]
    have hD2 : shannonEntropy (J.map (Prod.fst ∘ Prod.fst)) = shannonEntropy p := by
      have h1 : J.map (Prod.fst ∘ Prod.fst) = p := by
        apply probDist_eq_of_pmf; intro k₁'
        simp only [ProbDist.map, Function.comp_apply, J, join, ProbDist.prod, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single k₁']
        · simp only [↓reduceIte, ← mul_sum, ProbDist.sum_one, mul_one]
        · intro k₁a _ hne; refine Finset.sum_eq_zero fun k₂a _ => Finset.sum_eq_zero fun y' _ => by simp [hne]
        · intro h; exact absurd (mem_univ k₁') h
      rw [h1]
    rw [hA, hB, hC, hD2]
    simp only [Function.comp_apply]
    rw [hD1]; ring
  have hboth : (plain C k p q a b).tests.both = gain (p.prod q) (C.experiment k).W (fun _ => ()) := by
    dsimp only [tests]
    have : Subsingleton (Fin (plain C k p q a b).nV₁p) := by dsimp [plain]; infer_instance
    have : Subsingleton (Fin (plain C k p q a b).nV₂p) := by dsimp [plain]; infer_instance
    have : Subsingleton (Fin (plain C k p q a b).nU × Fin (plain C k p q a b).nU₁ × Fin (plain C k p q a b).nU₂) := by
      dsimp [plain]; infer_instance
    rw [cmi_subsingleton_left _ (plain C k p q a b).v₁p,
      cmi_subsingleton_left _ (plain C k p q a b).v₂p,
      sub_zero, sub_zero, cmi_subsingleton_cond _ _ _ (plain C k p q a b).f₀]
    rw [← hmi_both, mi_unfold, mi_unfold]
    have h1 : shannonEntropy ((plain C k p q a b).joint.map (fun ω => ((plain C k p q a b).yCSI ω,
        (plain C k p q a b).v₁c ω, (plain C k p q a b).v₂c ω))) =
        shannonEntropy ((plain C k p q a b).joint.map (plain C k p q a b).yCSI) := by
      have : Subsingleton (Fin (plain C k p q a b).nV₁c × Fin (plain C k p q a b).nV₂c) := by
        dsimp [plain]; infer_instance
      exact shannonEntropy_map_pair_subsingleton (plain C k p q a b).joint
        (plain C k p q a b).yCSI (fun ω => ((plain C k p q a b).v₁c ω, (plain C k p q a b).v₂c ω))
    have h2 : shannonEntropy ((plain C k p q a b).joint.map (fun ω => (((plain C k p q a b).k₁ ω, (plain C k p q a b).k₂ ω),
        (plain C k p q a b).yCSI ω, (plain C k p q a b).v₁c ω, (plain C k p q a b).v₂c ω))) =
        shannonEntropy ((plain C k p q a b).joint.map (fun ω => (((plain C k p q a b).k₁ ω, (plain C k p q a b).k₂ ω),
        (plain C k p q a b).yCSI ω))) := by
      have : Subsingleton (Fin (plain C k p q a b).nV₁c × Fin (plain C k p q a b).nV₂c) := by
        dsimp [plain]; infer_instance
      have heq : (fun ω => (((plain C k p q a b).k₁ ω, (plain C k p q a b).k₂ ω),
          (plain C k p q a b).yCSI ω, (plain C k p q a b).v₁c ω, (plain C k p q a b).v₂c ω)) =
          (fun p => (p.1.1, p.1.2, p.2)) ∘ (fun ω => ((((plain C k p q a b).k₁ ω, (plain C k p q a b).k₂ ω),
            (plain C k p q a b).yCSI ω), ((plain C k p q a b).v₁c ω, (plain C k p q a b).v₂c ω))) := rfl
      rw [heq, shannonEntropy_map_comp_inj _ _ (fun x y h => by
        simp only [Prod.mk.injEq] at h; exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2)]
      exact shannonEntropy_map_pair_subsingleton (plain C k p q a b).joint
        (fun ω => (((plain C k p q a b).k₁ ω, (plain C k p q a b).k₂ ω), (plain C k p q a b).yCSI ω))
        (fun ω => ((plain C k p q a b).v₁c ω, (plain C k p q a b).v₂c ω))
    rw [h1, h2]
  have hout : (plain C k p q a b).tests.outputRoom = gain (p.prod q) (C.experiment k).W (fun _ => ()) := by
    dsimp only [tests]
    have : Subsingleton (Fin (plain C k p q a b).nV₁c) := by dsimp [plain]; infer_instance
    have : Subsingleton (Fin (plain C k p q a b).nV₂c) := by dsimp [plain]; infer_instance
    have : Subsingleton (Fin (plain C k p q a b).nV₁p) := by dsimp [plain]; infer_instance
    have : Subsingleton (Fin (plain C k p q a b).nV₂p) := by dsimp [plain]; infer_instance
    rw [cmi_subsingleton_left _ (plain C k p q a b).v₁c,
      cmi_subsingleton_left _ (plain C k p q a b).v₂c,
      cmi_subsingleton_left _ (plain C k p q a b).v₁p,
      cmi_subsingleton_left _ (plain C k p q a b).v₂p]
    linarith [hmi_both]
  have hloss₁ : (plain C k p q a b).tests.loss₁ = risk p q (C.experiment k).left a := by
    have hunif : ∀ x : Fin 1, (ProbDist.uniform : ProbDist (Fin 1)).pmf x = 1 := by
      intro x; simp [ProbDist.uniform]
    have hunif2 : ∀ x : Fin 1 × Fin 1, (ProbDist.uniform : ProbDist (Fin 1 × Fin 1)).pmf x = 1 := by
      intro x; simp [ProbDist.uniform]
    change ∑ ω : Fin 1 × Fin 1 × Fin 1 × Strat C.Z₁ C.X₁ k × Strat C.Z₂ C.X₂ k × Traj C k × (Fin 1 × Fin 1) × (Fin 1 × Fin 1),
      (plain C k p q a b).joint.pmf ω *
        ((∑ i : Fin k, C.d₁ (ω.2.2.2.2.2.1.1 i) (a ω.2.2.2.1 ω.2.2.2.2.2.1.2.2.1 i)) / (k : ℝ)) = _
    simp only [plain, joint, u, u₁, u₂, k₁, k₂, traj, z₁, v₁c, v₁p, v₂c, v₂p,
      hunif, hunif2, one_mul, mul_one, risk, experiment, Fintype.sum_prod_type, Fin.sum_univ_one]
    refine Finset.sum_congr rfl fun k₁a _ => ?_
    refine Finset.sum_congr rfl fun k₂a _ => ?_
    simp_rw [mul_sum]
    refine Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ =>
      Finset.sum_congr rfl fun t3 _ => Finset.sum_congr rfl fun t4 _ => by ring
  have hloss₂ : (plain C k p q a b).tests.loss₂ = risk q p (C.experiment k).right b := by
    have hunif : ∀ x : Fin 1, (ProbDist.uniform : ProbDist (Fin 1)).pmf x = 1 := by
      intro x; simp [ProbDist.uniform]
    have hunif2 : ∀ x : Fin 1 × Fin 1, (ProbDist.uniform : ProbDist (Fin 1 × Fin 1)).pmf x = 1 := by
      intro x; simp [ProbDist.uniform]
    change ∑ ω : Fin 1 × Fin 1 × Fin 1 × Strat C.Z₁ C.X₁ k × Strat C.Z₂ C.X₂ k × Traj C k × (Fin 1 × Fin 1) × (Fin 1 × Fin 1),
      (plain C k p q a b).joint.pmf ω *
        ((∑ i : Fin k, C.d₂ (ω.2.2.2.2.2.1.1 i) (b ω.2.2.2.2.1 ω.2.2.2.2.2.1.2.2.2 i)) / (k : ℝ)) = _
    simp only [plain, joint, u, u₁, u₂, k₁, k₂, traj, z₂, v₁c, v₁p, v₂c, v₂p,
      hunif, hunif2, one_mul, mul_one, risk, experiment, Fintype.sum_prod_type, Fin.sum_univ_one]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂a _ => ?_
    refine Finset.sum_congr rfl fun k₁a _ => ?_
    simp_rw [mul_sum]
    refine Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ =>
      Finset.sum_congr rfl fun t3 _ => Finset.sum_congr rfl fun t4 _ => by ring
  exact tests_eq_of_fields hcrib₁ hcrib₂ hown₁ hown₂ hboth hout hloss₁ hloss₂

end LlloyLaw

/-- Set of LLLOY inner-bound Tests (Liu et al., 2025, Thm. 1, (7), (9)-(12)) on W^(k). -/
def llloyTests (C : GeneralChannel) (k : ℕ) : Set Tests :=
  { t | ∃ L : LlloyLaw C k, t = L.tests }

/-- Normalized closed convexified k-letter LLLOY strategy region L_k (eq. (5)). -/
def llloyLevel (C : GeneralChannel) (k : ℕ) : Set Point :=
  Strategy.level (Strategy.regionFrom (llloyTests C)) k

theorem llloyTests_plain (C : GeneralChannel) (k : ℕ)
    (p : ProbDist (C.experiment k).K) (q : ProbDist (C.experiment k).L)
    (a : (C.experiment k).K → (C.experiment k).A)
    (b : (C.experiment k).L → (C.experiment k).B) :
    (C.experiment k).plain p q a b ∈ llloyTests C k :=
  ⟨LlloyLaw.plain C k p q a b, (LlloyLaw.plain_tests C k p q a b).symm⟩

/-- Theorem 3(c). Liu et al. (2025, Theorem 1) supplies superchannel
achievability, with either floor or ceiling message counts. The coding
hypothesis uses normalized rates and no physical-channel codes. -/
theorem exhaustion_llloy (C : GeneralChannel)
    (coding : ∀ k : ℕ, 0 < k → regionFrom (llloyTests C) k ⊆
      closure (Adaptive.achievable C k false ∪ Adaptive.achievable C k true)) :
    closure (⋃ i : ℕ, llloyLevel C (i + 1)) = C.capacity := by
  rw [C.capacity_eq_operational]
  refine test_exhaustion C.experiment (llloyTests C) (fun k _ => C.llloyTests_plain k) ?_
    (sharing (reset_concat (B := C.costBound) (fun _ hn => C.limited_experiment hn)
      (fun _ _ hp hq => ⟨C.reset_experiment hp hq⟩)) (fun n _ => C.nonempty_experiment n))
  intro k hk
  exact (coding k hk).trans (closure_minimal
    (Set.union_subset (Adaptive.achievable_operational hk)
      (Adaptive.achievable_operational hk)) isClosed_closure)

end GeneralChannel

open Lean in
run_cmd do
  for n in #[``GeneralChannel.LlloyLaw.joint, ``GeneralChannel.LlloyLaw.tests,
      ``GeneralChannel.LlloyLaw.plain_tests, ``GeneralChannel.llloyTests,
      ``GeneralChannel.llloyLevel, ``GeneralChannel.llloyTests_plain,
      ``GeneralChannel.exhaustion_llloy] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
