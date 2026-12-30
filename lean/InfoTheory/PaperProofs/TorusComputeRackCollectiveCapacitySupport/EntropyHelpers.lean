import InfoTheory.Bridge.CoverThomas

/-!
# Entropy Calculus Helpers for Interactive Protocol Converses

Lightweight wrappers around `InfoTheory.Bridge.CoverThomas` for random variables defined as
functions `f : Ω → α` on a finite probability space `(Ω, P)`:
- `ent P f := H(f(Ω))`
- `cent P f g := H(f(Ω) | g(Ω))`
- `mi P f g := I(f(Ω); g(Ω))`
- `cmi P f g h := I(f(Ω); g(Ω) | h(Ω))`
together with chain rules, deterministic-map invariance, subadditivity over `Fin N`,
expectation over an independent randomness variable `R`, and Kraft/fixed-budget bit bounds.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity

section RVNotation

variable {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- Shannon entropy `H(f(Ω))` of a random variable `f : Ω → α` under `P`. -/
noncomputable def ent (P : ProbDist Ω) (f : Ω → α) : ℝ :=
  shannonEntropy (P.map f)

/-- Conditional entropy `H(f(Ω) | g(Ω))` under `P`. -/
noncomputable def cent (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) : ℝ :=
  condEntropy (P.mapPair f g)

/-- Mutual information `I(f(Ω); g(Ω))` under `P`. -/
noncomputable def mi (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) : ℝ :=
  mutualInfo (P.mapPair f g)

/-- Conditional mutual information `I(f(Ω); g(Ω) | h(Ω))` under `P`. -/
noncomputable def cmi (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) : ℝ :=
  condMutualInfo (P.map (fun ω => (f ω, g ω, h ω)))

lemma probDist_map_comp (P : ProbDist Ω) (f : Ω → α) (g : α → β) :
    (P.map f).map g = P.map (g ∘ f) := by
  classical
  cases P with
  | mk pmf hnn hsum =>
    simp only [ProbDist.map, ProbDist.mk.injEq]
    funext b
    simp only [Function.comp_apply]
    have h1 : ∀ a : α, (if g a = b then ∑ ω : Ω, if f ω = a then pmf ω else 0 else 0) =
        ∑ ω : Ω, if g a = b ∧ f ω = a then pmf ω else 0 := by
      intro a
      split_ifs with hga
      · refine Finset.sum_congr rfl fun ω _ => by simp [hga]
      · symm; refine Finset.sum_eq_zero fun ω _ => by simp [hga]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (f ω)]
    · simp
    · intro a _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma probDist_mapPair_fst (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    (P.mapPair f g).fst = P.map f := by
  classical
  cases P with
  | mk pmf hnn hsum =>
    simp only [ProbDist.mapPair, ProbDist.fst, ProbDist.map, ProbDist.mk.injEq]
    funext a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (g ω)]
    · simp
    · intro b _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma probDist_mapPair_snd (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    (P.mapPair f g).snd = P.map g := by
  classical
  cases P with
  | mk pmf hnn hsum =>
    simp only [ProbDist.mapPair, ProbDist.snd, ProbDist.map, ProbDist.mk.injEq]
    funext b
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_eq_single (f ω)]
    · simp
    · intro a _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma ent_congr_equiv (P : ProbDist Ω) (f : Ω → α) (e : α ≃ β) :
    ent P (e ∘ f) = ent P f := by
  unfold ent
  rw [← probDist_map_comp]
  exact shannonEntropy_map_equiv e (P.map f)

lemma cent_eq_sub (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    cent P f g = ent P (fun ω => (f ω, g ω)) - ent P g := by
  unfold cent condEntropy ent
  rw [probDist_mapPair_snd]
  rfl

lemma mi_eq_sub (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    mi P f g = ent P f - cent P f g := by
  unfold mi mutualInfo cent condEntropy ent
  rw [probDist_mapPair_fst, probDist_mapPair_snd]
  ring

lemma cmi_eq_cent_sub (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    cmi P f g h = cent P f h - cent P f (fun ω => (g ω, h ω)) := by
  unfold cmi condMutualInfo cent condEntropy
  dsimp only
  rw [probDist_map_comp, probDist_map_comp, probDist_map_comp,
    probDist_mapPair_snd, probDist_mapPair_snd]
  unfold ProbDist.mapPair
  change shannonEntropy (P.map (fun ω => (f ω, h ω))) +
      shannonEntropy (P.map (fun ω => (g ω, h ω))) -
      shannonEntropy (P.map (fun ω => (f ω, g ω, h ω))) -
      shannonEntropy (P.map h) =
    (shannonEntropy (P.map (fun ω => (f ω, h ω))) - shannonEntropy (P.map h)) -
      (shannonEntropy (P.map (fun ω => (f ω, g ω, h ω))) -
        shannonEntropy (P.map (fun ω => (g ω, h ω))))
  ring

lemma cmi_symm (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    cmi P f g h = cmi P g f h := by
  unfold cmi condMutualInfo
  dsimp only
  simp_rw [probDist_map_comp]
  have heq : shannonEntropy (P.map (fun ω => (f ω, g ω, h ω))) =
      shannonEntropy (P.map (fun ω => (g ω, f ω, h ω))) := by
    let e : (α × β × γ) ≃ (β × α × γ) :=
      { toFun := fun t => (t.2.1, t.1, t.2.2)
        invFun := fun t => (t.2.1, t.1, t.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have := shannonEntropy_map_equiv e (P.map (fun ω => (f ω, g ω, h ω)))
    rw [probDist_map_comp] at this
    exact this.symm
  change shannonEntropy (P.map (fun ω => (f ω, h ω))) +
      shannonEntropy (P.map (fun ω => (g ω, h ω))) -
      shannonEntropy (P.map (fun ω => (f ω, g ω, h ω))) -
      shannonEntropy (P.map h) =
    shannonEntropy (P.map (fun ω => (g ω, h ω))) +
      shannonEntropy (P.map (fun ω => (f ω, h ω))) -
      shannonEntropy (P.map (fun ω => (g ω, f ω, h ω))) -
      shannonEntropy (P.map h)
  rw [heq]
  ring

lemma cent_nonneg (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) : 0 ≤ cent P f g :=
  condEntropy_nonneg (P.mapPair f g)

lemma cmi_nonneg (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    0 ≤ cmi P f g h :=
  condMutualInfo_nonneg (P.map (fun ω => (f ω, g ω, h ω)))

lemma cent_le_ent (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    cent P f g ≤ ent P f := by
  have hmi : 0 ≤ mi P f g := mutualInfo_nonneg (P.mapPair f g)
  rw [mi_eq_sub] at hmi
  linarith

lemma cent_pair_le_right (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    cent P f (fun ω => (g ω, h ω)) ≤ cent P f h := by
  have hcmi := cmi_nonneg P f g h
  rw [cmi_eq_cent_sub] at hcmi
  linarith

/-- If `f` is a deterministic function of `g`, then `H(f, g) = H(g)` and `H(f | g) = 0`. -/
lemma ent_pair_of_det (P : ProbDist Ω) {f : Ω → α} {g : Ω → β} (φ : β → α)
    (hdet : ∀ ω, f ω = φ (g ω)) :
    ent P (fun ω => (f ω, g ω)) = ent P g := by
  classical
  unfold ent
  have hpmf : ∀ a b, (P.map (fun ω => (f ω, g ω))).pmf (a, b) =
      if a = φ b then (P.map g).pmf b else 0 := by
    intro a b
    unfold ProbDist.map
    dsimp only
    split_ifs with ha
    · subst ha
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hiff : (f ω, g ω) = (φ b, b) ↔ g ω = b := by
        constructor
        · intro h; exact (Prod.mk.inj h).2
        · intro h; exact Prod.ext ((hdet ω).trans (congrArg φ h)) h
      by_cases hg : g ω = b
      · have hfg : f ω = φ b := (hdet ω).trans (congrArg φ hg)
        simp [hg, hfg]
      · simp [hg]
    · refine Finset.sum_eq_zero fun ω _ => ?_
      have hne : (f ω, g ω) ≠ (a, b) := by
        intro heq
        have h1 := (Prod.mk.inj heq).1
        have h2 := (Prod.mk.inj heq).2
        exact ha (h1.symm.trans ((hdet ω).trans (congrArg φ h2)))
      simp [hne]
  unfold shannonEntropy
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp_rw [hpmf]
  rw [Finset.sum_eq_single (φ b)]
  · simp
  · intro a _ hne; simp [hne, negPLogP_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma cent_of_det (P : ProbDist Ω) {f : Ω → α} {g : Ω → β} (φ : β → α)
    (hdet : ∀ ω, f ω = φ (g ω)) :
    cent P f g = 0 := by
  rw [cent_eq_sub, ent_pair_of_det P φ hdet, sub_self]

/-- Conditioning on a function of `g` is no stronger than conditioning on `g`:
    `H(f | φ(g)) ≥ H(f | g)`. -/
lemma cent_le_cent_comp (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (φ : β → γ) :
    cent P f g ≤ cent P f (φ ∘ g) := by
  have h1 : cent P f (fun ω => (g ω, φ (g ω))) ≤ cent P f (φ ∘ g) :=
    cent_pair_le_right P f g (φ ∘ g)
  have h2 : cent P f (fun ω => (g ω, φ (g ω))) = cent P f g := by
    rw [cent_eq_sub, cent_eq_sub]
    have ha : ent P (fun ω => (g ω, φ (g ω))) = ent P g := by
      have hswap : ent P (fun ω => (g ω, φ (g ω))) = ent P (fun ω => (φ (g ω), g ω)) :=
        (ent_congr_equiv P (fun ω => (φ (g ω), g ω)) (Equiv.prodComm γ β))
      rw [hswap]
      exact ent_pair_of_det P φ (fun _ => rfl)
    have hb : ent P (fun ω => (f ω, g ω, φ (g ω))) = ent P (fun ω => (f ω, g ω)) := by
      let e : (γ × (α × β)) ≃ (α × β × γ) :=
        { toFun := fun t => (t.2.1, t.2.2, t.1)
          invFun := fun t => (t.2.2, t.1, t.2.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hsw := ent_congr_equiv P (fun ω => (φ (g ω), (f ω, g ω))) e
      have heq1 : (e ∘ fun ω => (φ (g ω), (f ω, g ω))) = (fun ω => (f ω, g ω, φ (g ω))) := rfl
      rw [heq1] at hsw
      rw [hsw]
      exact ent_pair_of_det P (fun p : α × β => φ p.2) (fun _ => rfl)
    rw [ha, hb]
  linarith

/-- Chain rule for conditional entropy: `H(f, g | h) = H(g | h) + H(f | g, h)`. -/
lemma cent_pair_left (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    cent P (fun ω => (f ω, g ω)) h = cent P g h + cent P f (fun ω => (g ω, h ω)) := by
  rw [cent_eq_sub, cent_eq_sub, cent_eq_sub]
  have hassoc : ent P (fun ω => ((f ω, g ω), h ω)) = ent P (fun ω => (f ω, (g ω, h ω))) :=
    ent_congr_equiv P (fun ω => (f ω, (g ω, h ω))) (Equiv.prodAssoc α β γ).symm
  rw [hassoc]
  ring

/-- Subadditivity of conditional entropy: `H(f, g | h) ≤ H(f | h) + H(g | h)`. -/
lemma cent_pair_subadd (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    cent P (fun ω => (f ω, g ω)) h ≤ cent P f h + cent P g h := by
  rw [cent_pair_left]
  linarith [cent_pair_le_right P f g h]

/-- Subadditivity of conditional entropy over `Fin N`:
    `H((f 0, ..., f (N-1)) | g) ≤ ∑ i : Fin N, H(f i | g)`. -/
lemma cent_subadd_fin (P : ProbDist Ω) {N : ℕ} (f : Fin N → Ω → α) (g : Ω → β) :
    cent P (fun ω i => f i ω) g ≤ ∑ i : Fin N, cent P (f i) g := by
  induction N with
  | zero =>
    have hdet : ∀ ω, (fun i : Fin 0 => f i ω) = (fun i : Fin 0 => Fin.elim0 i) :=
      fun _ => funext fun i => Fin.elim0 i
    rw [cent_of_det P (fun _ (i : Fin 0) => Fin.elim0 i) hdet]
    simp
  | succ n ih =>
    let e : (α × (Fin n → α)) ≃ (Fin (n + 1) → α) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun h => (h 0, fun i => h i.succ)
        left_inv := fun p => by ext <;> simp
        right_inv := fun h => by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp }
    have hent_eq : cent P (fun ω i => f i ω) g =
        cent P (fun ω => (f 0 ω, fun i : Fin n => f i.succ ω)) g := by
      rw [cent_eq_sub, cent_eq_sub]
      congr 1
      let e2 : ((α × (Fin n → α)) × β) ≃ ((Fin (n + 1) → α) × β) := Equiv.prodCongr e (Equiv.refl β)
      have hcomp : (fun ω => (fun i => f i ω, g ω)) =
          e2 ∘ (fun ω => ((f 0 ω, fun i : Fin n => f i.succ ω), g ω)) := by
        funext ω
        apply Prod.ext
        · funext i
          refine Fin.cases ?_ ?_ i
          · simp [e2, e]
          · intro j; simp [e2, e]
        · rfl
      rw [hcomp]
      exact ent_congr_equiv P (fun ω => ((f 0 ω, fun i : Fin n => f i.succ ω), g ω)) e2
    rw [hent_eq, Fin.sum_univ_succ]
    have h1 := cent_pair_subadd P (f 0) (fun ω (i : Fin n) => f i.succ ω) g
    have h2 := ih (fun i => f i.succ)
    linarith

/-- Conditional entropy `H(f(X, R) | R)` for independent `(X, R) ~ P_X × P_R` equals
    `∑ r, P_R(r) * H(f(X, r))`. -/
lemma cent_prod_eq_expectation (PX : ProbDist α) (PR : ProbDist β) (f : α → β → γ) :
    cent (PX.prod PR) (fun p => f p.1 p.2) Prod.snd =
      ∑ r : β, PR.pmf r * ent PX (fun x => f x r) := by
  classical
  rw [cent_eq_sub]
  have hsnd : (PX.prod PR).map Prod.snd = PR := by
    cases PX with
    | mk px hpx0 hpx1 =>
      cases PR with
      | mk pr hpr0 hpr1 =>
        simp only [ProbDist.map, ProbDist.prod, ProbDist.mk.injEq]
        funext r
        rw [Fintype.sum_prod_type_right]
        rw [Finset.sum_eq_single r]
        · simp [← Finset.sum_mul, hpx1]
        · intro r' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ r) h
  have hpair_pmf : ∀ (c : γ) (r : β),
      ((PX.prod PR).map (fun p => (f p.1 p.2, p.2))).pmf (c, r) =
        PR.pmf r * (PX.map (fun x => f x r)).pmf c := by
    intro c r
    unfold ProbDist.map ProbDist.prod
    dsimp only
    rw [Fintype.sum_prod_type_right]
    rw [Finset.sum_eq_single r]
    · simp only [Prod.mk.injEq, and_true]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    · intro r' _ hne
      refine Finset.sum_eq_zero fun x _ => ?_
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ r) h
  unfold ent shannonEntropy
  rw [hsnd, Fintype.sum_prod_type_right]
  simp_rw [hpair_pmf]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : PR.pmf r ≤ 0
  · have hr0 : PR.pmf r = 0 := le_antisymm hr (PR.nonneg r)
    simp [hr0, negPLogP_zero]
  · have hrpos : 0 < PR.pmf r := lt_of_not_ge hr
    have hsum_q : ∑ c : γ, (PX.map (fun x => f x r)).pmf c = 1 := (PX.map (fun x => f x r)).sum_one
    have hsplit : ∀ c : γ,
        negPLogP (PR.pmf r * (PX.map (fun x => f x r)).pmf c) =
          PR.pmf r * negPLogP ((PX.map (fun x => f x r)).pmf c) +
            (PX.map (fun x => f x r)).pmf c * negPLogP (PR.pmf r) := by
      intro c
      set q := (PX.map (fun x => f x r)).pmf c
      by_cases hq : q ≤ 0
      · have hq0 : q = 0 := le_antisymm hq ((PX.map (fun x => f x r)).nonneg c)
        simp [hq0, negPLogP_zero]
      · have hqpos : 0 < q := lt_of_not_ge hq
        unfold negPLogP
        rw [if_neg (not_le.mpr (mul_pos hrpos hqpos)), if_neg hq, if_neg hr,
          log2_mul_pos hrpos hqpos]
        ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum_q, one_mul]
    ring

/-- Fixed-budget bound: if `|α| ≤ 2^b`, then `H(f(Ω)) ≤ b`. -/
lemma ent_le_of_card_le_two_pow (P : ProbDist Ω) (f : Ω → α) {b : ℕ}
    (hcard : Fintype.card α ≤ 2 ^ b) :
    ent P f ≤ (b : ℝ) := by
  have hne : Nonempty α := by
    by_contra hempty
    have h0 : Fintype.card α = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hempty)
    have hsum := (P.map f).sum_one
    have : (∑ a : α, (P.map f).pmf a) = 0 := by
      haveI : IsEmpty α := not_nonempty_iff.mp hempty
      simp
    linarith
  have h1 : shannonEntropy (P.map f) ≤ log2 (Fintype.card α : ℝ) :=
    shannonEntropy_le_log2_card (P.map f)
  have h2 : log2 (Fintype.card α : ℝ) ≤ (b : ℝ) := by
    unfold log2
    have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
    have hle : (Fintype.card α : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast hcard
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [div_le_iff₀ hlog2]
    calc Real.log (Fintype.card α : ℝ)
        ≤ Real.log ((2 : ℝ) ^ b) := Real.log_le_log hpos hle
      _ = (b : ℝ) * Real.log 2 := Real.log_pow 2 b
  exact le_trans h1 h2

/-- Prefix-free / uniquely decodable expected-length lower bound (Kraft–McMillan + Gibbs):
    if `code : α → List Bool` is injective and its image is uniquely decodable, then
    `H(f(Ω)) ≤ ∑ a, P(f(Ω) = a) * (code a).length`. -/
lemma ent_le_expected_length (P : ProbDist Ω) (f : Ω → α)
    (code : α → List Bool) (hinj : Function.Injective code)
    (hud : InformationTheory.IsUniquelyDecodable ((Finset.univ.image code : Finset (List Bool)) : Set (List Bool))) :
    ent P f ≤ ∑ a : α, (P.map f).pmf a * ((code a).length : ℝ) := by
  classical
  have hne : Nonempty α := by
    by_contra hempty
    haveI : IsEmpty α := not_nonempty_iff.mp hempty
    have hsum := (P.map f).sum_one
    simp at hsum
  have hkraft : ∑ a : α, ((1 : ℝ) / 2) ^ (code a).length ≤ 1 := by
    have hk := kraft_mcmillan_inequality (α := Bool) hud
    rw [Fintype.card_bool, Nat.cast_ofNat] at hk
    rw [Finset.sum_image (fun a _ b _ h => hinj h)] at hk
    exact hk
  set Z := ∑ a : α, ((1 : ℝ) / 2) ^ (code a).length
  have hZpos : 0 < Z := by
    obtain ⟨a0⟩ := hne
    have hterm : 0 < ((1 : ℝ) / 2) ^ (code a0).length := by positivity
    exact lt_of_lt_of_le hterm (Finset.single_le_sum
      (f := fun a : α => ((1 : ℝ) / 2) ^ (code a).length)
      (fun a _ => by positivity) (Finset.mem_univ a0))
  let Q : ProbDist α :=
    { pmf := fun a => ((1 : ℝ) / 2) ^ (code a).length / Z
      nonneg := fun a => div_nonneg (by positivity) hZpos.le
      sum_one := by rw [← Finset.sum_div, div_self (ne_of_gt hZpos)] }
  have hkl : 0 ≤ klDivergence (P.map f) Q :=
    klDivergence_nonneg (P.map f) Q (fun a ha => by
      exfalso
      have hpos : 0 < Q.pmf a := div_pos (by positivity) hZpos
      linarith)
  -- Expand `0 ≤ D(P_f ‖ Q) = -H(P_f) + ∑ p(a) * len(code a) + log2 Z ≤ -H(P_f) + ∑ p(a) * len(code a)`
  have hlogZ : log2 Z ≤ 0 := by
    unfold log2
    exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hZpos.le hkraft)
      (le_of_lt (Real.log_pos (by norm_num)))
  have hexpand : klDivergence (P.map f) Q =
      -ent P f + (∑ a : α, (P.map f).pmf a * ((code a).length : ℝ)) + log2 Z := by
    unfold klDivergence ent shannonEntropy
    have hsum1 : ∑ a : α, (P.map f).pmf a = 1 := (P.map f).sum_one
    have hterm : ∀ a : α,
        (if (P.map f).pmf a ≤ 0 then 0 else (P.map f).pmf a * log2 ((P.map f).pmf a / Q.pmf a)) =
          -negPLogP ((P.map f).pmf a) + (P.map f).pmf a * ((code a).length : ℝ) +
            (P.map f).pmf a * log2 Z := by
      intro a
      set p := (P.map f).pmf a
      by_cases hp : p ≤ 0
      · have hp0 : p = 0 := le_antisymm hp ((P.map f).nonneg a)
        simp [hp0, negPLogP_zero]
      · have hppos : 0 < p := lt_of_not_ge hp
        have hqpos : 0 < Q.pmf a := div_pos (by positivity) hZpos
        unfold negPLogP
        rw [if_neg hp, if_neg hp, log2_div_pos hppos hqpos]
        have hlogQ : log2 (Q.pmf a) = -((code a).length : ℝ) - log2 Z := by
          simp only [Q]
          rw [log2_div_pos (by positivity) hZpos]
          congr 1
          unfold log2
          rw [one_div, inv_pow, Real.log_inv, Real.log_pow]
          have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
          field_simp
        rw [hlogQ]
        ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hsum1, one_mul]
  linarith

end RVNotation

/-! ### 8. Finite-Support Entropy (`entAt`, `centAt`) and Per-Step Bit Accounting (`StepBitCode`) -/

section FiniteSupport

variable {Ω α β α' β' : Type*} [Fintype Ω]

/-- Shannon entropy of `f : Ω → α` on its finite image `Finset.univ.image f` (no `[Fintype α]`
    required). -/
noncomputable def entAt [DecidableEq α] (P : ProbDist Ω) (f : Ω → α) : ℝ :=
  ent P (fun x : Ω => (⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩ :
    { a : α // a ∈ Finset.univ.image f }))

/-- Conditional Shannon entropy `H(f | g)` on the finite images of `f` and `g` (no `[Fintype α]`
    or `[Fintype β]` required). -/
noncomputable def centAt [DecidableEq α] [DecidableEq β]
    (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) : ℝ :=
  cent P
    (fun x : Ω => (⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩ :
      { a : α // a ∈ Finset.univ.image f }))
    (fun x : Ω => (⟨g x, Finset.mem_image_of_mem g (Finset.mem_univ x)⟩ :
      { b : β // b ∈ Finset.univ.image g }))

/-- Helper: `ent P f` is invariant under post-composition by an injection `i : α → β` between
    finite types. -/
lemma ent_comp_inj [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (P : ProbDist Ω) (f : Ω → α) (i : α → β) (hi : Function.Injective i) :
    ent P (i ∘ f) = ent P f := by
  unfold ent shannonEntropy
  have hmap : ∀ a : α, (P.map (i ∘ f)).pmf (i a) = (P.map f).pmf a := by
    intro a
    simp only [ProbDist.map, Function.comp_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [hi.eq_iff]
  have hzero : ∀ b : β, b ∉ Finset.univ.image i → (P.map (i ∘ f)).pmf b = 0 := by
    intro b hb
    simp only [ProbDist.map, Function.comp_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hne : i (f x) ≠ b := fun h => hb (Finset.mem_image.mpr ⟨f x, Finset.mem_univ _, h⟩)
    simp [hne]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image i)) (fun b _ hb => by
    rw [hzero b hb, negPLogP_zero])]
  rw [Finset.sum_image (fun a _ a' _ h => hi h)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hmap a]

lemma entAt_eq_ent [Fintype α] [DecidableEq α] (P : ProbDist Ω) (f : Ω → α) :
    entAt P f = ent P f := by
  unfold entAt
  exact (ent_comp_inj P
    (fun x : Ω => (⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩ :
      { a : α // a ∈ Finset.univ.image f }))
    Subtype.val Subtype.val_injective).symm

lemma centAt_eq_cent [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    centAt P f g = cent P f g := by
  unfold centAt
  rw [cent_eq_sub, cent_eq_sub]
  let fSub : Ω → { a : α // a ∈ Finset.univ.image f } :=
    fun x => ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩
  let gSub : Ω → { b : β // b ∈ Finset.univ.image g } :=
    fun x => ⟨g x, Finset.mem_image_of_mem g (Finset.mem_univ x)⟩
  have h1 : ent P (fun x => (fSub x, gSub x)) = ent P (fun x => (f x, g x)) :=
    (ent_comp_inj P (fun x => (fSub x, gSub x))
      (fun p => (p.1.1, p.2.1))
      (fun p q h => Prod.ext (Subtype.ext (congrArg Prod.fst h))
        (Subtype.ext (congrArg Prod.snd h)))).symm
  have h2 : ent P gSub = ent P g := entAt_eq_ent P g
  exact congrArg₂ (· - ·) h1 h2

lemma entAt_congr_comp_inj [DecidableEq α] [DecidableEq β]
    (P : ProbDist Ω) (f : Ω → α) (i : α → β) (hi : Function.Injective i) :
    entAt P (i ∘ f) = entAt P f := by
  unfold entAt
  let fSub : Ω → { a : α // a ∈ Finset.univ.image f } :=
    fun x => ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩
  let emb : { a : α // a ∈ Finset.univ.image f } → { b : β // b ∈ Finset.univ.image (i ∘ f) } :=
    fun a => ⟨i a.1, by
      rcases Finset.mem_image.mp a.2 with ⟨x, hx, hfx⟩
      exact Finset.mem_image.mpr ⟨x, hx, congrArg i hfx⟩⟩
  have hemb : Function.Injective emb := fun a b h =>
    Subtype.ext (hi (congrArg Subtype.val h))
  have hcomp : (fun x : Ω => (⟨(i ∘ f) x, Finset.mem_image_of_mem (i ∘ f) (Finset.mem_univ x)⟩ :
      { b : β // b ∈ Finset.univ.image (i ∘ f) })) = emb ∘ fSub :=
    funext fun _ => Subtype.ext rfl
  rw [hcomp]
  exact ent_comp_inj P fSub emb hemb

lemma centAt_congr_comp_inj [DecidableEq α] [DecidableEq β] [DecidableEq α'] [DecidableEq β']
    (P : ProbDist Ω) (f : Ω → α) (g : Ω → β)
    (i₁ : α → α') (hi₁ : Function.Injective i₁)
    (i₂ : β → β') (hi₂ : Function.Injective i₂) :
    centAt P (i₁ ∘ f) (i₂ ∘ g) = centAt P f g := by
  unfold centAt
  rw [cent_eq_sub, cent_eq_sub]
  let fSub : Ω → { a : α // a ∈ Finset.univ.image f } :=
    fun x => ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩
  let gSub : Ω → { b : β // b ∈ Finset.univ.image g } :=
    fun x => ⟨g x, Finset.mem_image_of_mem g (Finset.mem_univ x)⟩
  let e₁ : { a : α // a ∈ Finset.univ.image f } → { a' : α' // a' ∈ Finset.univ.image (i₁ ∘ f) } :=
    fun a => ⟨i₁ a.1, by
      rcases Finset.mem_image.mp a.2 with ⟨x, hx, hfx⟩
      exact Finset.mem_image.mpr ⟨x, hx, congrArg i₁ hfx⟩⟩
  let e₂ : { b : β // b ∈ Finset.univ.image g } → { b' : β' // b' ∈ Finset.univ.image (i₂ ∘ g) } :=
    fun b => ⟨i₂ b.1, by
      rcases Finset.mem_image.mp b.2 with ⟨x, hx, hgx⟩
      exact Finset.mem_image.mpr ⟨x, hx, congrArg i₂ hgx⟩⟩
  have he₁ : Function.Injective e₁ := fun a b h => Subtype.ext (hi₁ (congrArg Subtype.val h))
  have he₂ : Function.Injective e₂ := fun a b h => Subtype.ext (hi₂ (congrArg Subtype.val h))
  have h1 : ent P (fun x => (e₁ (fSub x), e₂ (gSub x))) = ent P (fun x => (fSub x, gSub x)) :=
    ent_comp_inj P (fun x => (fSub x, gSub x))
      (fun p => (e₁ p.1, e₂ p.2))
      (fun p q h => Prod.ext (he₁ (congrArg Prod.fst h)) (he₂ (congrArg Prod.snd h)))
  have h2 : ent P (e₂ ∘ gSub) = ent P gSub := ent_comp_inj P gSub e₂ he₂
  have hcomp1 : (fun x : Ω => ((⟨(i₁ ∘ f) x, Finset.mem_image_of_mem (i₁ ∘ f) (Finset.mem_univ x)⟩ :
        { a' : α' // a' ∈ Finset.univ.image (i₁ ∘ f) }),
      (⟨(i₂ ∘ g) x, Finset.mem_image_of_mem (i₂ ∘ g) (Finset.mem_univ x)⟩ :
        { b' : β' // b' ∈ Finset.univ.image (i₂ ∘ g) }))) =
      fun x => (e₁ (fSub x), e₂ (gSub x)) :=
    funext fun _ => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  have hcomp2 : (fun x : Ω => (⟨(i₂ ∘ g) x, Finset.mem_image_of_mem (i₂ ∘ g) (Finset.mem_univ x)⟩ :
        { b' : β' // b' ∈ Finset.univ.image (i₂ ∘ g) })) = e₂ ∘ gSub :=
    funext fun _ => Subtype.ext rfl
  rw [hcomp1, hcomp2]
  exact congrArg₂ (· - ·) h1 h2

lemma entAt_nonneg [DecidableEq α] (P : ProbDist Ω) (f : Ω → α) : 0 ≤ entAt P f := by
  unfold entAt ent
  exact shannonEntropy_nonneg _

lemma entAt_le_log2_card_domain [DecidableEq α] [Nonempty Ω] (P : ProbDist Ω) (f : Ω → α) :
    entAt P f ≤ log2 (Fintype.card Ω : ℝ) := by
  unfold entAt ent
  let S := Finset.univ.image f
  have _ : Nonempty { a : α // a ∈ S } := by
    obtain ⟨x0⟩ := ‹Nonempty Ω›
    exact ⟨⟨f x0, Finset.mem_image_of_mem f (Finset.mem_univ x0)⟩⟩
  have h1 : shannonEntropy (P.map (fun x : Ω =>
      (⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩ : { a : α // a ∈ S }))) ≤
      log2 (Fintype.card { a : α // a ∈ S } : ℝ) :=
    shannonEntropy_le_log2_card _
  have hcard : Fintype.card { a : α // a ∈ S } ≤ Fintype.card Ω := by
    rw [Fintype.card_coe]
    exact Finset.card_image_le
  have hpos : (0 : ℝ) < (Fintype.card { a : α // a ∈ S } : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have h2 : log2 (Fintype.card { a : α // a ∈ S } : ℝ) ≤
      log2 (Fintype.card Ω : ℝ) := by
    unfold log2
    exact div_le_div_of_nonneg_right
      (Real.log_le_log hpos (by exact_mod_cast hcard))
      (le_of_lt (Real.log_pos (by norm_num)))
  exact le_trans h1 h2

/-- Per-step bit accounting (Definition 1(a)--(b)):
    - `.fixed b hfin hcard`: deterministic per-step bit budget `b` with finite alphabet `|α| ≤ 2^b`;
    - `.ud code hinj hud`: self-delimiting injective uniquely decodable binary code
      `code : α → List Bool` (covering all prefix-free codes over `{0, 1}^+`, even on infinite
      discrete alphabets), charging expected codeword length. -/
inductive StepBitCode (α : Type*) where
  | fixed (b : ℕ) (hfin : Fintype α) (hcard : @Fintype.card α hfin ≤ 2 ^ b)
  | ud (code : α → List Bool) (hinj : Function.Injective code)
       (hud : InformationTheory.IsUniquelyDecodable (Set.range code))

/-- Bit cost of a single transmitted message `a : α` under `c : StepBitCode α`. -/
def StepBitCode.bitVal {α : Type*} (c : StepBitCode α) (a : α) : ℝ :=
  match c with
  | .fixed b _ _ => (b : ℝ)
  | .ud code _ _ => ((code a).length : ℝ)

lemma StepBitCode.bitVal_nonneg {α : Type*} (c : StepBitCode α) (a : α) :
    0 ≤ c.bitVal a := by
  cases c <;> simp [StepBitCode.bitVal]

/-- Expected bit cost of `f : Ω → α` under distribution `P : ProbDist Ω`. -/
def StepBitCode.stepBitsAt {α : Type*} (c : StepBitCode α) (P : ProbDist Ω) (f : Ω → α) : ℝ :=
  ∑ x : Ω, P.pmf x * c.bitVal (f x)

lemma StepBitCode.stepBitsAt_fixed {α : Type*} (b : ℕ) (hfin : Fintype α)
    (hcard : @Fintype.card α hfin ≤ 2 ^ b) (P : ProbDist Ω) (f : Ω → α) :
    (StepBitCode.fixed b hfin hcard).stepBitsAt P f = (b : ℝ) := by
  simp [StepBitCode.stepBitsAt, StepBitCode.bitVal, ← Finset.sum_mul, P.sum_one]

lemma StepBitCode.stepBitsAt_nonneg {α : Type*} (c : StepBitCode α) (P : ProbDist Ω) (f : Ω → α) :
    0 ≤ c.stepBitsAt P f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (c.bitVal_nonneg (f x))

/-- Unified per-realization entropy-to-bits lower bound for both fixed per-step budgets and
    arbitrary (possibly infinite-alphabet) uniquely decodable / prefix-free binary codes. -/
lemma entAt_le_stepBitsAt [DecidableEq α] (c : StepBitCode α) (P : ProbDist Ω) (f : Ω → α) :
    entAt P f ≤ c.stepBitsAt P f := by
  cases c with
  | fixed b hfin hcard =>
    let _ : Fintype α := hfin
    rw [entAt_eq_ent, StepBitCode.stepBitsAt_fixed]
    exact ent_le_of_card_le_two_pow P f hcard
  | ud code hinj hud =>
    unfold entAt StepBitCode.stepBitsAt StepBitCode.bitVal
    dsimp only
    let S := Finset.univ.image f
    let fSub : Ω → { a : α // a ∈ S } := fun x => ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩
    let codeSub : { a : α // a ∈ S } → List Bool := fun a => code a.1
    have hinjSub : Function.Injective codeSub := fun a b h => Subtype.ext (hinj h)
    have hudSub : InformationTheory.IsUniquelyDecodable
        ((Finset.univ.image codeSub : Finset (List Bool)) : Set (List Bool)) := by
      intro L₁ L₂ h1 h2 hflat
      refine hud L₁ L₂ ?_ ?_ hflat
      · intro w hw
        rcases Finset.mem_image.mp (Finset.mem_coe.mp (h1 w hw)) with ⟨a, _, rfl⟩
        exact ⟨a.1, rfl⟩
      · intro w hw
        rcases Finset.mem_image.mp (Finset.mem_coe.mp (h2 w hw)) with ⟨a, _, rfl⟩
        exact ⟨a.1, rfl⟩
    have hlen := ent_le_expected_length P fSub codeSub hinjSub hudSub
    have hsum_eq : ∑ a : { a : α // a ∈ S }, (P.map fSub).pmf a * ((codeSub a).length : ℝ) =
        ∑ x : Ω, P.pmf x * ((code (f x)).length : ℝ) := by
      simp_rw [ProbDist.map, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (fSub x)]
      · simp [fSub, codeSub]
      · intro a _ hne
        have hne' : fSub x ≠ a := Ne.symm hne
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hlen.trans_eq hsum_eq

end FiniteSupport

end InfoTheory.PaperProofs.TorusComputeRackCollectiveCapacity
