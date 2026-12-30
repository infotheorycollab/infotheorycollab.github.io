import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.Separator
import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.Cumulative

/-! The single-copy auxiliary sequence of the converse of Theorem 1.

On the multi-copy space `(Ω, P)` with independent pairs `Z j = (X_j, Y_j) ~ μ` and *levels*
`lev t` (cumulative public information), draw `J ~ Unif[k]` independently and set
`V_t := (J, X_{<J}, Y_{>J}, lev t)`. This is the paper's sequence
`((J, X_{<J}, Y_{>J}), S, M_1, …, M_{2C})` written cumulatively (`V_t` carries `V_{≤t}`), which
has the same costs. Every single-copy cost is an average over `j` of multi-copy entropies
`E(s, t) = H(mtup s, lev t)` at the separators `D_j`, `D_{j+1}` and blocks `B_j`. -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

variable {Ω : Type} [Fintype Ω] {𝒳 𝒴 : Type} [Fintype 𝒳] [Fintype 𝒴] {k : ℕ}

/-- The mask of `V_1 = (X_{<j}, Y_{>j})`. -/
def maskS (k j : ℕ) : Mask k := (fun i => decide (i.val < j), fun i => decide (j < i.val))

/-- Generic step: revealing one more coordinate `W` (encoded as the mask `o`) on top of the mask
`s` gives the mask `d = s ⊔ o`. -/
lemma ent_add_coord (P : ProbDist Ω) (Z : Fin k → Ω → 𝒳 × 𝒴) {δ τ : Type} [Fintype δ] [Fintype τ]
    (W : Ω → δ) (T : Ω → τ) (s o d : Mask k) (hd : s.sup o = d) (hs : d.inf s = s)
    (dec : (Fin k → Option 𝒳 × Option 𝒴) → δ) (enc : δ → (Fin k → Option 𝒳 × Option 𝒴))
    (hdec : ∀ ω, dec (mtup Z d ω) = W ω) (henc : ∀ ω, enc (W ω) = mtup Z o ω) :
    ent P (fun ω => (W ω, mtup Z s ω, T ω)) = ent P (fun ω => (mtup Z d ω, T ω)) := by
  refine ent_congr P _ _ (fun q => (dec q.1, restrictT s q.1, q.2))
    (fun q => (mergeT q.2.1 (enc q.1), q.2.2)) (fun ω => ?_) (fun ω => ?_)
  · simp only [restrict_mtup, hs, hdec]
  · simp only [henc, merge_mtup, hd]

section Masks

variable (k)

def maskOY (j : ℕ) : Mask k := (fun _ => false, fun i => decide (i.val = j))
def maskOX (j : ℕ) : Mask k := (fun i => decide (i.val = j), fun _ => false)
def maskOXY (j : ℕ) : Mask k := (fun i => decide (i.val = j), fun i => decide (i.val = j))

lemma maskS_sup_OY (j : ℕ) : (maskS k j).sup (maskOY k j) = maskD k j := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [maskS, maskOY, maskD, Mask.sup] <;>
    by_cases h : i.val = j <;> by_cases h' : i.val < j <;> simp [h, h'] <;> omega

lemma maskD_inf_S (j : ℕ) : (maskD k j).inf (maskS k j) = maskS k j := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [maskS, maskD, Mask.inf] <;>
    by_cases h : i.val < j <;> by_cases h' : j < i.val <;> simp [h, h'] <;> omega

lemma maskS_sup_OX (j : ℕ) : (maskS k j).sup (maskOX k j) = maskD k (j + 1) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [maskS, maskOX, maskD, Mask.sup] <;>
    by_cases h : i.val = j <;> by_cases h' : i.val < j <;> simp [h, h'] <;> omega

lemma maskDsucc_inf_S (j : ℕ) : (maskD k (j + 1)).inf (maskS k j) = maskS k j := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [maskS, maskD, Mask.inf] <;>
    by_cases h : i.val < j <;> by_cases h' : j < i.val <;> simp [h, h'] <;> omega

lemma maskS_sup_OXY (j : ℕ) : (maskS k j).sup (maskOXY k j) = maskB k j := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [maskS, maskOXY, maskB, Mask.sup] <;>
    by_cases h : i.val = j <;> by_cases h' : i.val < j <;> simp [h, h'] <;> omega

lemma maskB_inf_S (j : ℕ) : (maskB k j).inf (maskS k j) = maskS k j := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [maskS, maskB, Mask.inf] <;>
    by_cases h : i.val < j <;> by_cases h' : j < i.val <;> simp [h, h'] <;> omega

end Masks

/-- `H(Y_j, X_{<j}, Y_{>j}, T) = H(D_j, T)`. -/
lemma ent_addY (P : ProbDist Ω) (Z : Fin k → Ω → 𝒳 × 𝒴) {τ : Type} [Fintype τ] (T : Ω → τ)
    (j : Fin k) :
    ent P (fun ω => ((Z j ω).2, mtup Z (maskS k j) ω, T ω)) =
      ent P (fun ω => (mtup Z (maskD k j) ω, T ω)) := by
  have hinj : Function.Injective (fun q : 𝒴 × (Fin k → Option 𝒳 × Option 𝒴) × τ =>
      ((some q.1 : Option 𝒴), q.2)) := by
    intro a b h; simp only [Prod.mk.injEq, Option.some.injEq] at h; exact Prod.ext h.1 h.2
  rw [← ent_comp_injective P _ _ hinj]
  refine ent_add_coord P Z (fun ω => (some (Z j ω).2 : Option 𝒴)) T _ (maskOY k j) _
    (maskS_sup_OY k j) (maskD_inf_S k j) (fun p => (p j).2)
    (fun o i => ((none : Option 𝒳), if i = j then o else none)) (fun ω => ?_) (fun ω => ?_)
  · simp [mtup, maskCoord, maskD]
  · funext i; simp only [mtup, maskCoord, maskOY]
    by_cases h : i = j
    · subst h; simp
    · have : i.val ≠ j.val := fun h' => h (Fin.ext h')
      simp [h, this]

/-- `H(X_j, X_{<j}, Y_{>j}, T) = H(D_{j+1}, T)`. -/
lemma ent_addX (P : ProbDist Ω) (Z : Fin k → Ω → 𝒳 × 𝒴) {τ : Type} [Fintype τ] (T : Ω → τ)
    (j : Fin k) :
    ent P (fun ω => ((Z j ω).1, mtup Z (maskS k j) ω, T ω)) =
      ent P (fun ω => (mtup Z (maskD k (j + 1)) ω, T ω)) := by
  have hinj : Function.Injective (fun q : 𝒳 × (Fin k → Option 𝒳 × Option 𝒴) × τ =>
      ((some q.1 : Option 𝒳), q.2)) := by
    intro a b h; simp only [Prod.mk.injEq, Option.some.injEq] at h; exact Prod.ext h.1 h.2
  rw [← ent_comp_injective P _ _ hinj]
  refine ent_add_coord P Z (fun ω => (some (Z j ω).1 : Option 𝒳)) T _ (maskOX k j) _
    (maskS_sup_OX k j) (maskDsucc_inf_S k j) (fun p => (p j).1)
    (fun o i => (if i = j then o else none, (none : Option 𝒴))) (fun ω => ?_) (fun ω => ?_)
  · simp [mtup, maskCoord, maskD]
  · funext i; simp only [mtup, maskCoord, maskOX]
    by_cases h : i = j
    · subst h; simp
    · have : i.val ≠ j.val := fun h' => h (Fin.ext h')
      simp [h, this]

/-- `H(X_j, Y_j, X_{<j}, Y_{>j}, T) = H(B_j, T)`. -/
lemma ent_addXY (P : ProbDist Ω) (Z : Fin k → Ω → 𝒳 × 𝒴) {τ : Type} [Fintype τ] (T : Ω → τ)
    (j : Fin k) :
    ent P (fun ω => (Z j ω, mtup Z (maskS k j) ω, T ω)) =
      ent P (fun ω => (mtup Z (maskB k j) ω, T ω)) := by
  have hinj : Function.Injective (fun q : (𝒳 × 𝒴) × (Fin k → Option 𝒳 × Option 𝒴) × τ =>
      (((some q.1.1 : Option 𝒳), (some q.1.2 : Option 𝒴)), q.2)) := by
    intro a b h
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    exact Prod.ext (Prod.ext h.1.1 h.1.2) h.2
  rw [← ent_comp_injective P _ _ hinj]
  refine ent_add_coord P Z (fun ω => ((some (Z j ω).1 : Option 𝒳), (some (Z j ω).2 : Option 𝒴)))
    T _ (maskOXY k j) _ (maskS_sup_OXY k j) (maskB_inf_S k j) (fun p => p j)
    (fun o i => if i = j then o else ((none : Option 𝒳), (none : Option 𝒴)))
    (fun ω => ?_) (fun ω => ?_)
  · simp [mtup, maskCoord, maskB]
  · funext i; simp only [mtup, maskCoord, maskOXY]
    by_cases h : i = j
    · subst h; simp
    · have : i.val ≠ j.val := fun h' => h (Fin.ext h')
      simp [h, this]

/-! ### The single-copy auxiliary sequence -/

variable [NeZero k] {τ : Type} [Fintype τ]

/-- Single-copy auxiliary sequence `V_t(J, ω) = (J, X_{<J}, Y_{>J}, lev t)`. -/
def scAux (μ : ProbDist (𝒳 × 𝒴)) (P : ProbDist Ω) (Z : Fin k → Ω → 𝒳 × 𝒴)
    (hlaw : ∀ j, P.map (Z j) = μ) (m : ℕ) (lev : ℕ → Ω → τ) : AuxSeq μ where
  Ω := Fin k × Ω
  P := (ProbDist.uniform : ProbDist (Fin k)).prod P
  X := fun x => (Z x.1 x.2).1
  Y := fun x => (Z x.1 x.2).2
  law := map_mixture_of_const ProbDist.uniform P (fun j ω => ((Z j ω).1, (Z j ω).2)) μ hlaw
  m := m
  β := Fin k × (Fin k → Option 𝒳 × Option 𝒴) × τ
  V := fun t x => (x.1, mtup Z (maskS k x.1) x.2, lev t x.2)

variable (μ : ProbDist (𝒳 × 𝒴)) (P : ProbDist Ω) (Z : Fin k → Ω → 𝒳 × 𝒴)
  (hlaw : ∀ j, P.map (Z j) = μ) (m : ℕ) (lev : ℕ → Ω → τ)

/-- Cumulative levels. -/
def LevCumulative (lev : ℕ → Ω → τ) : Prop :=
  ∀ u v : ℕ, u ≤ v → ∃ π : τ → τ, ∀ ω, lev u ω = π (lev v ω)

lemma scAux_cumulative (hc : LevCumulative lev) : (scAux μ P Z hlaw m lev).Cumulative := by
  intro u v huv
  obtain ⟨π, hπ⟩ := hc u v huv
  exact ⟨fun q => (q.1, q.2.1, π q.2.2), fun x => by simp [scAux, hπ]⟩

/-- Entropy of a labelled mixture under the uniform label. -/
lemma ent_uniform_mixture {ρ : Type} [Fintype ρ] (R : Fin k → Ω → ρ) :
    ent ((ProbDist.uniform : ProbDist (Fin k)).prod P) (fun x => (x.1, R x.1 x.2)) =
      log2 k + (1 / (k : ℝ)) * ∑ j, ent P (R j) := by
  rw [ent_label_mixture, InfoTheory.Known.shannonEntropy_uniform, Finset.mul_sum]
  simp [ProbDist.uniform, Fintype.card_fin]

/-- Level entropies `E(s, t) = H(mtup s, lev t)`. -/
def Elev (s : Mask k) (t : ℕ) : ℝ := ent P (fun ω => (mtup Z s ω, lev t ω))

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
