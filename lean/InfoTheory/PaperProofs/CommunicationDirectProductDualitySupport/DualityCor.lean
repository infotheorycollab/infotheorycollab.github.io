import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.Duality

/-! Theorem 2, Part 1, remaining claims: `Φ_f(0) = 0`; `E_f(r) = 0` for
`r ≥ log|𝒳| + log|𝒴|` (`log|𝒳|` under `Bob-only`); the threshold formula
`r_0(f) = sup_{λ ∈ (0,1]} Φ_f(λ)/λ` (`eq:r0-formula`); and `E_f(0) = Φ_f(1)`, which equals `1`
when `f` depends on `x` (`Bob-only`) or is nonconstant (`Both-local`), and `0` otherwise. -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

section General

variable {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] (P : ProbDist Ω)

lemma cmi_le_ce (A : Ω → α) (B : Ω → β) (C : Ω → γ) :
    condMutualInfo (P.map fun ω => (A ω, B ω, C ω)) ≤
      condEntropy (P.map fun ω => (A ω, C ω)) := by
  rw [condMutualInfo_map, condEntropy_map]
  have : ent P (fun ω => (B ω, C ω)) ≤ ent P (fun ω => (A ω, B ω, C ω)) :=
    ent_le_pair P A (fun ω => (B ω, C ω))
  linarith

lemma cmi_det (A : Ω → α) (B : Ω → β) (C : Ω → γ) (g : γ → β) (hB : ∀ ω, B ω = g (C ω)) :
    condMutualInfo (P.map fun ω => (A ω, B ω, C ω)) = 0 := by
  rw [condMutualInfo_map,
    ent_congr P (fun ω => (B ω, C ω)) C (fun c => (g c, c)) Prod.snd (fun ω => by rw [hB])
      (fun _ => rfl),
    ent_congr P (fun ω => (A ω, B ω, C ω)) (fun ω => (A ω, C ω)) (fun z => (z.1, g z.2, z.2))
      (fun z => (z.1, z.2.2)) (fun ω => by rw [hB]) (fun _ => rfl)]
  ring

lemma ce_det (A : Ω → α) (C : Ω → γ) (g : γ → α) (hA : ∀ ω, A ω = g (C ω)) :
    condEntropy (P.map fun ω => (A ω, C ω)) = 0 := by
  rw [condEntropy_map, ent_congr P (fun ω => (A ω, C ω)) C (fun c => (g c, c)) Prod.snd
    (fun ω => by rw [hA]) (fun _ => rfl), sub_self]

end General

variable {𝒳 𝒴 : Type} [Fintype 𝒳] [Fintype 𝒴] [Nonempty 𝒳] [Nonempty 𝒴]

lemma ce_le_log_card {Ω γ : Type} [Fintype Ω] [Fintype γ] (P : ProbDist Ω) (A : Ω → 𝒳)
    (C : Ω → γ) : condEntropy (P.map fun ω => (A ω, C ω)) ≤ log2 (Fintype.card 𝒳 : ℝ) :=
  condEntropy_le_log2_card _

/-- The two-step sequence `V = (X, Y)`. -/
def seqXY (μ : ProbDist (𝒳 × 𝒴)) : AuxSeq μ where
  Ω := 𝒳 × 𝒴
  P := μ
  X := Prod.fst
  Y := Prod.snd
  law := map_id_cdpd μ
  m := 2
  β := 𝒳 ⊕ 𝒴
  V := fun t ω => if t.val = 0 then Sum.inl ω.1 else Sum.inr ω.2

/-- The one-step sequence `V = X`. -/
def seqX (μ : ProbDist (𝒳 × 𝒴)) : AuxSeq μ where
  Ω := 𝒳 × 𝒴
  P := μ
  X := Prod.fst
  Y := Prod.snd
  law := map_id_cdpd μ
  m := 1
  β := 𝒳
  V := fun _ ω => ω.1

variable (f : 𝒳 → 𝒴 → Bool) (μ : ProbDist (𝒳 × 𝒴))

lemma seqXY_hY : (seqXY μ).hY f = 0 :=
  ce_det _ _ _ (fun c => f (Sum.elim id (fun _ => Classical.arbitrary 𝒳) (c.2 ⟨0, Nat.zero_lt_two⟩)) c.1)
    (fun _ => rfl)

lemma seqXY_hX : (seqXY μ).hX f = 0 :=
  ce_det _ _ _ (fun c => f c.1 (Sum.elim (fun _ => Classical.arbitrary 𝒴) id (c.2 ⟨1, Nat.one_lt_two⟩)))
    (fun _ => rfl)

lemma seqXY_h (c : OutConv) : (seqXY μ).h f c = 0 := by
  cases c
  · exact seqXY_hY f μ
  · show max _ _ = 0; rw [seqXY_hY, seqXY_hX, max_self]

lemma seqXY_b0 : (seqXY μ).b (0 : Fin 2) = 0 :=
  cmi_det _ _ _ _ (fun c => Sum.inl c.1) (fun _ => rfl)

lemma seqXY_a1 : (seqXY μ).a (1 : Fin 2) = 0 :=
  cmi_det _ _ _ _ (fun c => Sum.inr c.1) (fun _ => rfl)

lemma seqXY_a0 : (seqXY μ).a (0 : Fin 2) ≤ log2 (Fintype.card 𝒳 : ℝ) :=
  (cmi_le_ce _ _ _ _).trans (ce_le_log_card _ _ _)

lemma seqXY_b1 : (seqXY μ).b (1 : Fin 2) ≤ log2 (Fintype.card 𝒴 : ℝ) :=
  (cmi_le_ce _ _ _ _).trans (condEntropy_le_log2_card _)

lemma seqXY_L (c : OutConv) : (seqXY μ).L f c = 0 := by
  have hs : ∑ t : Fin (seqXY μ).m, min ((seqXY μ).a t) ((seqXY μ).b t) =
      ∑ t : Fin 2, min ((seqXY μ).a t) ((seqXY μ).b t) := rfl
  unfold AuxSeq.L
  rw [hs, Fin.sum_univ_two, seqXY_h, seqXY_b0, seqXY_a1]
  have h1 : 0 ≤ (seqXY μ).a (0 : Fin 2) := condMutualInfo_nonneg _
  have h2 : 0 ≤ (seqXY μ).b (1 : Fin 2) := condMutualInfo_nonneg _
  rw [min_eq_right h1, min_eq_left h2]
  ring

lemma seqXY_U (c : OutConv) :
    (seqXY μ).U f c ≤ log2 (Fintype.card 𝒳 : ℝ) + log2 (Fintype.card 𝒴 : ℝ) := by
  have hs : ∑ t : Fin (seqXY μ).m, max ((seqXY μ).a t) ((seqXY μ).b t) =
      ∑ t : Fin 2, max ((seqXY μ).a t) ((seqXY μ).b t) := rfl
  unfold AuxSeq.U
  rw [hs, Fin.sum_univ_two, seqXY_h, seqXY_b0, seqXY_a1]
  have h1 : 0 ≤ (seqXY μ).a (0 : Fin 2) := condMutualInfo_nonneg _
  have h2 : 0 ≤ (seqXY μ).b (1 : Fin 2) := condMutualInfo_nonneg _
  rw [max_eq_left h1, max_eq_right h2]
  have := seqXY_a0 μ
  have := seqXY_b1 μ
  linarith

lemma seqX_L : (seqX μ).L f .bobOnly = 0 := by
  have hh : (seqX μ).hY f = 0 :=
    ce_det _ _ _ (fun c => f (c.2 ⟨0, Nat.one_pos⟩) c.1) (fun _ => rfl)
  have hb : (seqX μ).b (0 : Fin 1) = 0 := cmi_det _ _ _ _ (fun c => c.1) (fun _ => rfl)
  have hs : ∑ t : Fin (seqX μ).m, min ((seqX μ).a t) ((seqX μ).b t) =
      ∑ t : Fin 1, min ((seqX μ).a t) ((seqX μ).b t) := rfl
  unfold AuxSeq.L
  rw [hs, Fin.sum_univ_one, hb]
  have h1 : 0 ≤ (seqX μ).a (0 : Fin 1) := condMutualInfo_nonneg _
  rw [min_eq_right h1]
  show (seqX μ).hY f + 0 = 0
  rw [hh]; ring

lemma seqX_U : (seqX μ).U f .bobOnly ≤ log2 (Fintype.card 𝒳 : ℝ) := by
  have hh : (seqX μ).hY f = 0 :=
    ce_det _ _ _ (fun c => f (c.2 ⟨0, Nat.one_pos⟩) c.1) (fun _ => rfl)
  have hb : (seqX μ).b (0 : Fin 1) = 0 := cmi_det _ _ _ _ (fun c => c.1) (fun _ => rfl)
  have hs : ∑ t : Fin (seqX μ).m, max ((seqX μ).a t) ((seqX μ).b t) =
      ∑ t : Fin 1, max ((seqX μ).a t) ((seqX μ).b t) := rfl
  unfold AuxSeq.U
  rw [hs, Fin.sum_univ_one, hb]
  have h1 : 0 ≤ (seqX μ).a (0 : Fin 1) := condMutualInfo_nonneg _
  rw [max_eq_left h1]
  show (seqX μ).hY f + _ ≤ _
  rw [hh, zero_add]
  exact (cmi_le_ce _ _ _ _).trans (ce_le_log_card _ _ _)

/-- The rate above which `E_f` vanishes: `log|𝒳|` (`Bob-only`), `log|𝒳| + log|𝒴|`
(`Both-local`). -/
def rBound (𝒳 𝒴 : Type) [Fintype 𝒳] [Fintype 𝒴] : OutConv → ℝ
  | .bobOnly => log2 (Fintype.card 𝒳 : ℝ)
  | .bothLocal => log2 (Fintype.card 𝒳 : ℝ) + log2 (Fintype.card 𝒴 : ℝ)

lemma exists_L_zero (c : OutConv) : ∃ A : AuxSeq μ, A.L f c = 0 ∧ A.U f c ≤ rBound 𝒳 𝒴 c := by
  cases c
  · exact ⟨seqX μ, seqX_L f μ, seqX_U f μ⟩
  · exact ⟨seqXY μ, seqXY_L f μ _, seqXY_U f μ _⟩

lemma rBound_nonneg (c : OutConv) : 0 ≤ rBound 𝒳 𝒴 c := by
  have hX : 0 ≤ log2 (Fintype.card 𝒳 : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)) (Real.log_pos one_lt_two).le
  have hY : 0 ≤ log2 (Fintype.card 𝒴 : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos)) (Real.log_pos one_lt_two).le
  cases c
  · exact hX
  · exact add_nonneg hX hY

variable (c : OutConv)

/-- `Φ_f(0) = 0`. -/
theorem Phi_zero : Phi f c 0 = 0 := by
  apply le_antisymm
  · refine csSup_le (range_mu_nonempty _) ?_
    rintro _ ⟨μ, rfl⟩
    obtain ⟨A, hL, -⟩ := exists_L_zero f μ c
    refine (PhiMu_le_val f c μ le_rfl zero_le_one A).trans ?_
    rw [hL]; simp
  · exact Phi_nonneg f c le_rfl zero_le_one

/-- `E_f(r) = 0` for every `r ≥ log|𝒳| + log|𝒴|` (`log|𝒳|` under `Bob-only`). -/
theorem Ef_eq_zero_of_ge {r : ℝ} (hr : rBound 𝒳 𝒴 c ≤ r) : Ef f c r = 0 := by
  have hr0 : 0 ≤ r := (rBound_nonneg (𝒳 := 𝒳) (𝒴 := 𝒴) c).trans hr
  apply le_antisymm
  · refine csSup_le (range_mu_nonempty _) ?_
    rintro _ ⟨μ, rfl⟩
    obtain ⟨A, hL, hU⟩ := exists_L_zero f μ c
    refine (csInf_le (EfMu_bdd f c μ r) ⟨A, rfl⟩).trans ?_
    simp only [hL]
    exact max_le le_rfl (by linarith)
  · exact Ef_nonneg f c hr0

/-- The zero-exponent threshold `r_0(f) = inf{r ≥ 0 : E_f(r) = 0}`. -/
def r0 (f : 𝒳 → 𝒴 → Bool) (c : OutConv) : ℝ := sInf {r : ℝ | 0 ≤ r ∧ Ef f c r = 0}

lemma Phi_le_mul_rBound {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    Phi f c lam ≤ lam * rBound 𝒳 𝒴 c := by
  have := Phi_sub_le_Ef f c h0 h1 (rBound_nonneg (𝒳 := 𝒳) (𝒴 := 𝒴) c)
  rw [Ef_eq_zero_of_ge f c le_rfl] at this
  linarith

lemma ratio_bdd : BddAbove ((fun lam => Phi f c lam / lam) '' Set.Ioc 0 1) :=
  ⟨rBound 𝒳 𝒴 c, by
    rintro _ ⟨lam, ⟨h0, h1⟩, rfl⟩
    rw [div_le_iff₀ h0]
    have := Phi_le_mul_rBound f c h0.le h1
    linarith⟩

lemma ratio_nonempty : ((fun lam => Phi f c lam / lam) '' Set.Ioc 0 1).Nonempty :=
  ⟨_, ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩⟩

/-- For `r ≥ 0`, `E_f(r) = 0` iff `Φ_f(λ) ≤ λ r` on `(0, 1]`, i.e. iff `sup Φ_f(λ)/λ ≤ r`. -/
lemma Ef_eq_zero_iff {r : ℝ} (hr : 0 ≤ r) :
    Ef f c r = 0 ↔ sSup ((fun lam => Phi f c lam / lam) '' Set.Ioc 0 1) ≤ r := by
  constructor
  · intro hE
    refine csSup_le (ratio_nonempty f c) ?_
    rintro _ ⟨lam, ⟨h0, h1⟩, rfl⟩
    have := Phi_sub_le_Ef f c h0.le h1 hr
    rw [hE] at this
    rw [div_le_iff₀ h0]; linarith
  · intro hS
    apply le_antisymm
    · rw [fenchel_dual f c hr]
      refine csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
      rintro _ ⟨lam, ⟨h0, h1⟩, rfl⟩
      rcases h0.eq_or_lt with h | h
      · subst h; simp [Phi_zero]
      · have hle : Phi f c lam / lam ≤ r :=
          (le_csSup (ratio_bdd f c) ⟨lam, ⟨h, h1⟩, rfl⟩).trans hS
        rw [div_le_iff₀ h] at hle
        show Phi f c lam - lam * r ≤ 0
        linarith
    · exact Ef_nonneg f c hr

/-- **Theorem 2, Part 1 (`eq:r0-formula`).** `r_0(f) = sup_{λ ∈ (0,1]} Φ_f(λ)/λ`, and
`r_0(f) ≤ log|𝒳| + log|𝒴|` (`≤ log|𝒳|` under `Bob-only`). -/
theorem r0_formula :
    r0 f c = sSup ((fun lam => Phi f c lam / lam) '' Set.Ioc 0 1) ∧ r0 f c ≤ rBound 𝒳 𝒴 c := by
  set S := sSup ((fun lam => Phi f c lam / lam) '' Set.Ioc 0 1)
  have hS0 : 0 ≤ S := by
    refine le_trans ?_ (le_csSup (ratio_bdd f c) ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩)
    simp only [div_one]
    exact Phi_nonneg f c zero_le_one le_rfl
  have hset : {r : ℝ | 0 ≤ r ∧ Ef f c r = 0} = Set.Ici S := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · rintro ⟨hr, hE⟩; exact (Ef_eq_zero_iff f c hr).mp hE
    · intro h; exact ⟨hS0.trans h, (Ef_eq_zero_iff f c (hS0.trans h)).mpr h⟩
  have hr0 : r0 f c = S := by unfold r0; rw [hset, csInf_Ici]
  refine ⟨hr0, ?_⟩
  rw [hr0]
  exact (Ef_eq_zero_iff f c (rBound_nonneg (𝒳 := 𝒳) (𝒴 := 𝒴) c)).mp (Ef_eq_zero_of_ge f c le_rfl)

/-! ### `E_f(0) = Φ_f(1)` and its value -/

namespace AuxSeq

variable {μ} (A : AuxSeq μ)

lemma hY_add_ge :
    HFY f μ ≤ A.hY f + condMutualInfo (A.P.map fun ω => (A.X ω, A.full ω, A.Y ω)) := by
  set F : A.Ω → Bool := fun ω => f (A.X ω) (A.Y ω)
  have hFY : HFY f μ = ent A.P (fun ω => (F ω, A.Y ω)) - ent A.P A.Y := by
    unfold HFY
    rw [condEntropy_map, ← A.ent_law (fun xy => (f xy.1 xy.2, xy.2)), ← A.ent_law (fun xy => xy.2)]
  have hY : A.hY f = ent A.P (fun ω => (F ω, A.Y ω, A.full ω)) -
      ent A.P (fun ω => (A.Y ω, A.full ω)) := by
    unfold AuxSeq.hY; rw [condEntropy_map]
  have mY := ent_cond_mono A.P A.full A.X (fun ω => (F ω, A.Y ω))
  have r1 : ent A.P (fun ω => (A.full ω, A.X ω, F ω, A.Y ω)) =
      ent A.P (fun ω => (A.X ω, A.full ω, A.Y ω)) :=
    ent_congr _ _ _ (fun q => (q.2.1, q.1, f q.1 q.2.2, q.2.2)) (fun q => (q.2.1, q.1, q.2.2.2))
      (fun _ => rfl) (fun _ => rfl)
  have r2 : ent A.P (fun ω => (A.X ω, F ω, A.Y ω)) = ent A.P (fun ω => (A.X ω, A.Y ω)) :=
    ent_congr _ _ _ (fun q => (q.1, f q.1 q.2, q.2)) (fun q => (q.1, q.2.2)) (fun _ => rfl)
      (fun _ => rfl)
  have r3 : ent A.P (fun ω => (A.full ω, F ω, A.Y ω)) = ent A.P (fun ω => (F ω, A.Y ω, A.full ω)) :=
    ent_congr _ _ _ (fun q => (q.2.2, q.1, q.2.1)) (fun q => (q.2.1, q.2.2, q.1)) (fun _ => rfl)
      (fun _ => rfl)
  have r4 : ent A.P (fun ω => (A.full ω, A.Y ω)) = ent A.P (fun ω => (A.Y ω, A.full ω)) :=
    ent_congr _ _ _ (fun q => (q.2, q.1)) (fun q => (q.2, q.1)) (fun _ => rfl) (fun _ => rfl)
  rw [r1, r2, r3] at mY
  rw [condMutualInfo_map, r4, hFY, hY]
  linarith

lemma hX_add_ge :
    HFX f μ ≤ A.hX f + condMutualInfo (A.P.map fun ω => (A.Y ω, A.full ω, A.X ω)) := by
  set F : A.Ω → Bool := fun ω => f (A.X ω) (A.Y ω)
  have hFX : HFX f μ = ent A.P (fun ω => (F ω, A.X ω)) - ent A.P A.X := by
    unfold HFX
    rw [condEntropy_map, ← A.ent_law (fun xy => (f xy.1 xy.2, xy.1)), ← A.ent_law (fun xy => xy.1)]
  have hX : A.hX f = ent A.P (fun ω => (F ω, A.X ω, A.full ω)) -
      ent A.P (fun ω => (A.X ω, A.full ω)) := by
    unfold AuxSeq.hX; rw [condEntropy_map]
  have mX := ent_cond_mono A.P A.full A.Y (fun ω => (F ω, A.X ω))
  have s1 : ent A.P (fun ω => (A.full ω, A.Y ω, F ω, A.X ω)) =
      ent A.P (fun ω => (A.Y ω, A.full ω, A.X ω)) :=
    ent_congr _ _ _ (fun q => (q.2.1, q.1, f q.2.2 q.1, q.2.2)) (fun q => (q.2.1, q.1, q.2.2.2))
      (fun _ => rfl) (fun _ => rfl)
  have s2 : ent A.P (fun ω => (A.Y ω, F ω, A.X ω)) = ent A.P (fun ω => (A.Y ω, A.X ω)) :=
    ent_congr _ _ _ (fun q => (q.1, f q.2 q.1, q.2)) (fun q => (q.1, q.2.2)) (fun _ => rfl)
      (fun _ => rfl)
  have s3 : ent A.P (fun ω => (A.full ω, F ω, A.X ω)) = ent A.P (fun ω => (F ω, A.X ω, A.full ω)) :=
    ent_congr _ _ _ (fun q => (q.2.2, q.1, q.2.1)) (fun q => (q.2.1, q.2.2, q.1)) (fun _ => rfl)
      (fun _ => rfl)
  have s4 : ent A.P (fun ω => (A.full ω, A.X ω)) = ent A.P (fun ω => (A.X ω, A.full ω)) :=
    ent_congr _ _ _ (fun q => (q.2, q.1)) (fun q => (q.2, q.1)) (fun _ => rfl) (fun _ => rfl)
  rw [s1, s2, s3] at mX
  rw [condMutualInfo_map, s4, hFX, hX]
  linarith

/-- `U(μ, V) ≥ H_μ(F | Y)`. -/
lemma HFY_le_U (c : OutConv) : HFY f μ ≤ A.U f c := by
  have h1 := A.hY_add_ge f
  rw [← A.sum_a] at h1
  have h2 : A.hY f ≤ A.h f c := by
    cases c
    · exact le_rfl
    · exact le_max_left _ _
  have h3 : ∑ t, A.a t ≤ ∑ t, max (A.a t) (A.b t) :=
    Finset.sum_le_sum fun t _ => le_max_left _ _
  unfold U; linarith

/-- `U(μ, V) ≥ H_μ(F | X)` under `Both-local`. -/
lemma HFX_le_U : HFX f μ ≤ A.U f .bothLocal := by
  have h1 := A.hX_add_ge f
  rw [← A.sum_b] at h1
  have h2 : A.hX f ≤ A.h f .bothLocal := le_max_right _ _
  have h3 : ∑ t, A.b t ≤ ∑ t, max (A.a t) (A.b t) :=
    Finset.sum_le_sum fun t _ => le_max_right _ _
  unfold U; linarith

end AuxSeq

lemma empty_hY : (AuxSeq.empty μ).hY f = HFY f μ := by
  unfold AuxSeq.hY HFY
  rw [condEntropy_map, condEntropy_map]
  have e1 : ent (AuxSeq.empty μ).P (fun ω => (f ((AuxSeq.empty μ).X ω) ((AuxSeq.empty μ).Y ω),
      (AuxSeq.empty μ).Y ω, (AuxSeq.empty μ).full ω)) =
      ent (AuxSeq.empty μ).P (fun ω => (f ((AuxSeq.empty μ).X ω) ((AuxSeq.empty μ).Y ω),
        (AuxSeq.empty μ).Y ω)) :=
    ent_congr _ _ _ (fun q => (q.1, q.2,
        (fun t => Fin.elim0 t : Fin (AuxSeq.empty μ).m → (AuxSeq.empty μ).β))) (fun q => (q.1, q.2.1))
      (fun ω => Prod.ext rfl (Prod.ext rfl (funext fun t => Fin.elim0 t))) (fun _ => rfl)
  have e2 : ent (AuxSeq.empty μ).P (fun ω => ((AuxSeq.empty μ).Y ω, (AuxSeq.empty μ).full ω)) =
      ent (AuxSeq.empty μ).P (AuxSeq.empty μ).Y :=
    ent_congr _ _ _ (fun q => (q,
        (fun t => Fin.elim0 t : Fin (AuxSeq.empty μ).m → (AuxSeq.empty μ).β))) (fun q => q.1)
      (fun ω => Prod.ext rfl (funext fun t => Fin.elim0 t)) (fun _ => rfl)
  rw [e1, e2]
  rfl

lemma empty_hX : (AuxSeq.empty μ).hX f = HFX f μ := by
  unfold AuxSeq.hX HFX
  rw [condEntropy_map, condEntropy_map]
  have e1 : ent (AuxSeq.empty μ).P (fun ω => (f ((AuxSeq.empty μ).X ω) ((AuxSeq.empty μ).Y ω),
      (AuxSeq.empty μ).X ω, (AuxSeq.empty μ).full ω)) =
      ent (AuxSeq.empty μ).P (fun ω => (f ((AuxSeq.empty μ).X ω) ((AuxSeq.empty μ).Y ω),
        (AuxSeq.empty μ).X ω)) :=
    ent_congr _ _ _ (fun q => (q.1, q.2,
        (fun t => Fin.elim0 t : Fin (AuxSeq.empty μ).m → (AuxSeq.empty μ).β))) (fun q => (q.1, q.2.1))
      (fun ω => Prod.ext rfl (Prod.ext rfl (funext fun t => Fin.elim0 t))) (fun _ => rfl)
  have e2 : ent (AuxSeq.empty μ).P (fun ω => ((AuxSeq.empty μ).X ω, (AuxSeq.empty μ).full ω)) =
      ent (AuxSeq.empty μ).P (AuxSeq.empty μ).X :=
    ent_congr _ _ _ (fun q => (q,
        (fun t => Fin.elim0 t : Fin (AuxSeq.empty μ).m → (AuxSeq.empty μ).β))) (fun q => q.1)
      (fun ω => Prod.ext rfl (funext fun t => Fin.elim0 t)) (fun _ => rfl)
  rw [e1, e2]
  rfl

/-- `h(μ, ∅)`: `H_μ(F|Y)` (`Bob-only`), `max{H_μ(F|Y), H_μ(F|X)}` (`Both-local`). -/
def hEmpty (f : 𝒳 → 𝒴 → Bool) (μ : ProbDist (𝒳 × 𝒴)) : OutConv → ℝ
  | .bobOnly => HFY f μ
  | .bothLocal => max (HFY f μ) (HFX f μ)

lemma PhiMu_one : PhiMu f c μ 1 = hEmpty f μ c := by
  have hval : ∀ A : AuxSeq μ, (1 - 1) * A.L f c + 1 * A.U f c = A.U f c := fun A => by ring
  have hlow : ∀ A : AuxSeq μ, hEmpty f μ c ≤ A.U f c := by
    intro A
    cases c
    · exact A.HFY_le_U f _
    · exact max_le (A.HFY_le_U f _) (A.HFX_le_U f)
  have hemp : (AuxSeq.empty μ).U f c = hEmpty f μ c := by
    rw [AuxSeq.empty_U]
    cases c
    · exact empty_hY f μ
    · show max _ _ = max _ _; rw [empty_hY, empty_hX]
  apply le_antisymm
  · refine (PhiMu_le_val f c μ zero_le_one le_rfl (AuxSeq.empty μ)).trans ?_
    rw [hval, hemp]
  · refine le_csInf ⟨_, ⟨AuxSeq.empty μ, rfl⟩⟩ ?_
    rintro _ ⟨A, rfl⟩
    show hEmpty f μ c ≤ (1 - 1) * A.L f c + 1 * A.U f c
    rw [hval]; exact hlow A

/-- **`E_f(0) = Φ_f(1) = sup_μ h(μ, ∅)`.** -/
theorem Ef_zero_eq : Ef f c 0 = sSup (Set.range fun μ : ProbDist (𝒳 × 𝒴) => hEmpty f μ c) := by
  rw [Ef_zero_eq_Phi_one]
  unfold Phi
  simp_rw [PhiMu_one]

/-- A two-point law `½ δ_{p} + ½ δ_{q}`. -/
def twoPoint (p q : 𝒳 × 𝒴) : ProbDist (𝒳 × 𝒴) :=
  (bern (1 / 2) (by norm_num) (by norm_num)).map fun b => if b then q else p

lemma bern_half_ent : shannonEntropy (bern (1 / 2) (by norm_num) (by norm_num)) = 1 := by
  have := InfoTheory.Known.binaryEntropy_half
  unfold shannonEntropy
  rw [Fintype.sum_bool]
  unfold binaryEntropy at this
  have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [e] at this
  show negPLogP (if true then (1 / 2 : ℝ) else 1 - 1 / 2) +
    negPLogP (if false then (1 / 2 : ℝ) else 1 - 1 / 2) = 1
  simp only [↓reduceIte, Bool.false_eq_true, e]
  exact this

/-- Conditional entropy of a Boolean label that is injective on the two points and a
conditioning variable that is constant on them. -/
lemma two_point_ce {γ : Type} [Fintype γ] (p q : 𝒳 × 𝒴) (G : 𝒳 × 𝒴 → Bool) (K : 𝒳 × 𝒴 → γ)
    (hG : G p ≠ G q) (hK : K p = K q) :
    condEntropy ((twoPoint p q).map fun xy => (G xy, K xy)) = 1 := by
  unfold twoPoint
  rw [map_comp_eq]
  have := condEntropy_map (bern (1 / 2) (by norm_num) (by norm_num))
    (fun b => G (if b then q else p)) (fun b => K (if b then q else p))
  refine this.trans ?_
  have hK' : (fun b : Bool => K (if b then q else p)) = fun _ => K p := by
    funext b; cases b <;> simp [hK]
  have hinj : Function.Injective (fun b : Bool => (G (if b then q else p), K (if b then q else p))) := by
    intro b b' h
    have h1 := congrArg Prod.fst h
    cases b <;> cases b' <;> simp at h1 <;> first | rfl | exact absurd h1 hG | exact absurd h1.symm hG
  rw [hK', ent_const, sub_zero]
  have := ent_comp_injective (bern (1 / 2) (by norm_num) (by norm_num)) id _ hinj
  refine this.trans ?_
  unfold ent
  rw [map_id_cdpd]
  exact bern_half_ent

/-- **`E_f(0)` under `Bob-only`.** `E_f(0) = 1` if `f` depends on `x`. -/
theorem Ef_zero_bob_of_dep (h : ∃ x₀ x₁ y₀, f x₀ y₀ ≠ f x₁ y₀) : Ef f .bobOnly 0 = 1 := by
  obtain ⟨x₀, x₁, y₀, hne⟩ := h
  apply le_antisymm (Ef_le_one f _ le_rfl)
  rw [Ef_zero_eq]
  have hbdd : BddAbove (Set.range fun μ : ProbDist (𝒳 × 𝒴) => hEmpty f μ .bobOnly) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨μ, rfl⟩
    show hEmpty f μ _ ≤ 1
    rw [← PhiMu_one]
    exact PhiMu_le_one f _ μ zero_le_one le_rfl
  refine le_trans (le_of_eq ?_) (le_csSup hbdd ⟨twoPoint (x₀, y₀) (x₁, y₀), rfl⟩)
  exact (two_point_ce (x₀, y₀) (x₁, y₀) (fun xy => f xy.1 xy.2) Prod.snd hne rfl).symm

/-- `E_f(0) = 0` under `Bob-only` if `f` does not depend on `x`. -/
theorem Ef_zero_bob_of_indep (h : ∀ x x' y, f x y = f x' y) : Ef f .bobOnly 0 = 0 := by
  apply le_antisymm _ (Ef_nonneg f _ le_rfl)
  rw [Ef_zero_eq]
  refine csSup_le (range_mu_nonempty _) ?_
  rintro _ ⟨μ, rfl⟩
  exact le_of_eq (ce_det μ _ _ (fun y => f (Classical.arbitrary 𝒳) y) (fun xy => h _ _ _))

/-- **`E_f(0)` under `Both-local`.** `E_f(0) = 1` if `f` is nonconstant. -/
theorem Ef_zero_both_of_nonconst (h : ∃ x y x' y', f x y ≠ f x' y') : Ef f .bothLocal 0 = 1 := by
  obtain ⟨x, y, x', y', hne⟩ := h
  apply le_antisymm (Ef_le_one f _ le_rfl)
  rw [Ef_zero_eq]
  have hbdd : BddAbove (Set.range fun μ : ProbDist (𝒳 × 𝒴) => hEmpty f μ .bothLocal) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨μ, rfl⟩
    show hEmpty f μ _ ≤ 1
    rw [← PhiMu_one]
    exact PhiMu_le_one f _ μ zero_le_one le_rfl
  by_cases hcol : f x y = f x' y
  · -- the row of `x'` is nonconstant
    have hrow : f x' y ≠ f x' y' := hcol ▸ hne
    refine le_trans ?_ (le_csSup hbdd ⟨twoPoint (x', y) (x', y'), rfl⟩)
    refine le_trans (le_of_eq ?_) (le_max_right _ _)
    exact (two_point_ce (x', y) (x', y') (fun xy => f xy.1 xy.2) Prod.fst hrow rfl).symm
  · refine le_trans ?_ (le_csSup hbdd ⟨twoPoint (x, y) (x', y), rfl⟩)
    refine le_trans (le_of_eq ?_) (le_max_left _ _)
    exact (two_point_ce (x, y) (x', y) (fun xy => f xy.1 xy.2) Prod.snd hcol rfl).symm

/-- `E_f(0) = 0` under `Both-local` if `f` is constant. -/
theorem Ef_zero_both_of_const (h : ∀ x y x' y', f x y = f x' y') : Ef f .bothLocal 0 = 0 := by
  apply le_antisymm _ (Ef_nonneg f _ le_rfl)
  rw [Ef_zero_eq]
  refine csSup_le (range_mu_nonempty _) ?_
  rintro _ ⟨μ, rfl⟩
  have h1 : HFY f μ = 0 :=
    ce_det μ _ _ (fun y => f (Classical.arbitrary 𝒳) y) (fun xy => h _ _ _ _)
  have h2 : HFX f μ = 0 :=
    ce_det μ _ _ (fun x => f x (Classical.arbitrary 𝒴)) (fun xy => h _ _ _ _)
  show max _ _ ≤ 0
  rw [h1, h2, max_self]

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
