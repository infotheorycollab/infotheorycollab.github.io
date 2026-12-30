import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.SingleCopy

/-! Costs of the single-copy sequence `scAux` in terms of multi-copy level entropies. -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

variable {Ω : Type} [Fintype Ω] {𝒳 𝒴 : Type} [Fintype 𝒳] [Fintype 𝒴] {k : ℕ} [NeZero k]
  {τ : Type} [Fintype τ]
  (μ : ProbDist (𝒳 × 𝒴)) (P : ProbDist Ω) (Z : Fin k → Ω → 𝒳 × 𝒴)
  (hlaw : ∀ j, P.map (Z j) = μ) (m : ℕ) (lev : ℕ → Ω → τ)

/-- Output-augmented level entropies `H(mtup s, F_j, lev t)`. -/
def EFlev (f : 𝒳 → 𝒴 → Bool) (j : Fin k) (s : Mask k) (t : ℕ) : ℝ :=
  ent P (fun ω => (mtup Z s ω, (f (Z j ω).1 (Z j ω).2, lev t ω)))

local notation "𝔸" => scAux μ P Z hlaw m lev

lemma sc_XYV (t : Fin m) :
    ent (𝔸).P (fun x => ((𝔸).X x, (𝔸).Y x, (𝔸).V t x)) =
      log2 k + (1 / (k : ℝ)) * ∑ j : Fin k, Elev P Z lev (maskB k j) t := by
  have e : ent (𝔸).P (fun x => ((𝔸).X x, (𝔸).Y x, (𝔸).V t x)) =
      ent ((ProbDist.uniform : ProbDist (Fin k)).prod P)
        (fun x => (x.1, (Z x.1 x.2, mtup Z (maskS k x.1) x.2, lev t x.2))) :=
    ent_congr _ _ _ (fun q => (q.2.1.1, q.2.1.2, (q.1, q.2.2.1, q.2.2.2)))
      (fun q => (q.2.2.1, ((q.1, q.2.1), q.2.2.2.1, q.2.2.2.2))) (fun _ => rfl) (fun _ => rfl)
  rw [e, ent_uniform_mixture P (fun j ω => (Z j ω, mtup Z (maskS k j) ω, lev t ω))]
  congr 2
  exact Finset.sum_congr rfl fun j _ => ent_addXY P Z (lev t) j

lemma sc_YV (t : Fin m) :
    ent (𝔸).P (fun x => ((𝔸).Y x, (𝔸).V t x)) =
      log2 k + (1 / (k : ℝ)) * ∑ j : Fin k, Elev P Z lev (maskD k j) t := by
  have e : ent (𝔸).P (fun x => ((𝔸).Y x, (𝔸).V t x)) =
      ent ((ProbDist.uniform : ProbDist (Fin k)).prod P)
        (fun x => (x.1, ((Z x.1 x.2).2, mtup Z (maskS k x.1) x.2, lev t x.2))) :=
    ent_congr _ _ _ (fun q => (q.2.1, (q.1, q.2.2.1, q.2.2.2)))
      (fun q => (q.2.1, (q.1, q.2.2.1, q.2.2.2))) (fun _ => rfl) (fun _ => rfl)
  rw [e, ent_uniform_mixture P (fun j ω => ((Z j ω).2, mtup Z (maskS k j) ω, lev t ω))]
  congr 2
  exact Finset.sum_congr rfl fun j _ => ent_addY P Z (lev t) j

lemma sc_XV (t : Fin m) :
    ent (𝔸).P (fun x => ((𝔸).X x, (𝔸).V t x)) =
      log2 k + (1 / (k : ℝ)) * ∑ j : Fin k, Elev P Z lev (maskD k (j + 1)) t := by
  have e : ent (𝔸).P (fun x => ((𝔸).X x, (𝔸).V t x)) =
      ent ((ProbDist.uniform : ProbDist (Fin k)).prod P)
        (fun x => (x.1, ((Z x.1 x.2).1, mtup Z (maskS k x.1) x.2, lev t x.2))) :=
    ent_congr _ _ _ (fun q => (q.2.1, (q.1, q.2.2.1, q.2.2.2)))
      (fun q => (q.2.1, (q.1, q.2.2.1, q.2.2.2))) (fun _ => rfl) (fun _ => rfl)
  rw [e, ent_uniform_mixture P (fun j ω => ((Z j ω).1, mtup Z (maskS k j) ω, lev t ω))]
  congr 2
  exact Finset.sum_congr rfl fun j _ => ent_addX P Z (lev t) j

lemma sc_FYV (f : 𝒳 → 𝒴 → Bool) (t : Fin m) :
    ent (𝔸).P (fun x => (f ((𝔸).X x) ((𝔸).Y x), (𝔸).Y x, (𝔸).V t x)) =
      log2 k + (1 / (k : ℝ)) * ∑ j : Fin k, EFlev P Z lev f j (maskD k j) t := by
  have e : ent (𝔸).P (fun x => (f ((𝔸).X x) ((𝔸).Y x), (𝔸).Y x, (𝔸).V t x)) =
      ent ((ProbDist.uniform : ProbDist (Fin k)).prod P)
        (fun x => (x.1, ((Z x.1 x.2).2, mtup Z (maskS k x.1) x.2,
          (f (Z x.1 x.2).1 (Z x.1 x.2).2, lev t x.2)))) :=
    ent_congr _ _ _ (fun q => (q.2.2.2.1, q.2.1, (q.1, q.2.2.1, q.2.2.2.2)))
      (fun q => (q.2.2.1, (q.2.1, q.2.2.2.1, (q.1, q.2.2.2.2)))) (fun _ => rfl) (fun _ => rfl)
  rw [e, ent_uniform_mixture P (fun j ω => ((Z j ω).2, mtup Z (maskS k j) ω,
    (f (Z j ω).1 (Z j ω).2, lev t ω)))]
  congr 2
  exact Finset.sum_congr rfl fun j _ => ent_addY P Z (fun ω => (f (Z j ω).1 (Z j ω).2, lev t ω)) j

lemma sc_FXV (f : 𝒳 → 𝒴 → Bool) (t : Fin m) :
    ent (𝔸).P (fun x => (f ((𝔸).X x) ((𝔸).Y x), (𝔸).X x, (𝔸).V t x)) =
      log2 k + (1 / (k : ℝ)) * ∑ j : Fin k, EFlev P Z lev f j (maskD k (j + 1)) t := by
  have e : ent (𝔸).P (fun x => (f ((𝔸).X x) ((𝔸).Y x), (𝔸).X x, (𝔸).V t x)) =
      ent ((ProbDist.uniform : ProbDist (Fin k)).prod P)
        (fun x => (x.1, ((Z x.1 x.2).1, mtup Z (maskS k x.1) x.2,
          (f (Z x.1 x.2).1 (Z x.1 x.2).2, lev t x.2)))) :=
    ent_congr _ _ _ (fun q => (q.2.2.2.1, q.2.1, (q.1, q.2.2.1, q.2.2.2.2)))
      (fun q => (q.2.2.1, (q.2.1, q.2.2.2.1, (q.1, q.2.2.2.2)))) (fun _ => rfl) (fun _ => rfl)
  rw [e, ent_uniform_mixture P (fun j ω => ((Z j ω).1, mtup Z (maskS k j) ω,
    (f (Z j ω).1 (Z j ω).2, lev t ω)))]
  congr 2
  exact Finset.sum_congr rfl fun j _ => ent_addX P Z (fun ω => (f (Z j ω).1 (Z j ω).2, lev t ω)) j

variable {μ P Z hlaw m lev}

/-- `k a_{s+1} = ∑_j [E(B_j,s) + E(D_j,s+1) - E(B_j,s+1) - E(D_j,s)]`. -/
lemma sc_a_succ (hc : LevCumulative lev) (t s : Fin m) (hts : t.val = s.val + 1) :
    (𝔸).a t = (1 / (k : ℝ)) * ∑ j : Fin k,
      (Elev P Z lev (maskB k j) s + Elev P Z lev (maskD k j) t
        - Elev P Z lev (maskB k j) t - Elev P Z lev (maskD k j) s) := by
  rw [AuxSeq.a_succ _ (scAux_cumulative μ P Z hlaw m lev hc) t s hts,
    sc_XYV, sc_YV, sc_XYV, sc_YV]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- `k b_{s+1} = ∑_j [E(B_j,s) + E(D_{j+1},s+1) - E(B_j,s+1) - E(D_{j+1},s)]`. -/
lemma sc_b_succ (hc : LevCumulative lev) (t s : Fin m) (hts : t.val = s.val + 1) :
    (𝔸).b t = (1 / (k : ℝ)) * ∑ j : Fin k,
      (Elev P Z lev (maskB k j) s + Elev P Z lev (maskD k (j + 1)) t
        - Elev P Z lev (maskB k j) t - Elev P Z lev (maskD k (j + 1)) s) := by
  rw [AuxSeq.b_succ _ (scAux_cumulative μ P Z hlaw m lev hc) t s hts,
    sc_XYV, sc_XV, sc_XYV, sc_XV]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

lemma sc_hY (f : 𝒳 → 𝒴 → Bool) (hc : LevCumulative lev) (last : Fin m) (hl : last.val + 1 = m) :
    (𝔸).hY f = (1 / (k : ℝ)) * ∑ j : Fin k,
      (EFlev P Z lev f j (maskD k j) last - Elev P Z lev (maskD k j) last) := by
  rw [AuxSeq.hY_eq _ f (scAux_cumulative μ P Z hlaw m lev hc) last hl, sc_FYV, sc_YV]
  simp only [Finset.sum_sub_distrib]
  ring

lemma sc_hX (f : 𝒳 → 𝒴 → Bool) (hc : LevCumulative lev) (last : Fin m) (hl : last.val + 1 = m) :
    (𝔸).hX f = (1 / (k : ℝ)) * ∑ j : Fin k,
      (EFlev P Z lev f j (maskD k (j + 1)) last - Elev P Z lev (maskD k (j + 1)) last) := by
  rw [AuxSeq.hX_eq _ f (scAux_cumulative μ P Z hlaw m lev hc) last hl, sc_FXV, sc_XV]
  simp only [Finset.sum_sub_distrib]
  ring

/-! ### The first step `V_0 = (J, X_{<J}, Y_{>J})` costs nothing. -/

lemma Elev_const (s : Mask k) (t : ℕ) (c : τ) (h0 : ∀ ω, lev t ω = c) :
    Elev P Z lev s t = ent P (mtup Z s) :=
  ent_congr P _ _ (fun p => (p, c)) (fun q => q.1) (fun ω => by simp [h0]) (fun _ => rfl)

lemma sc_ent_XY : ent (𝔸).P (fun x => ((𝔸).X x, (𝔸).Y x)) = shannonEntropy μ := by
  unfold ent; rw [(𝔸).law]

lemma sc_ent_Y : ent (𝔸).P (𝔸).Y = shannonEntropy (μ.map Prod.snd) := by
  unfold ent
  have := map_mixture_of_const (ProbDist.uniform : ProbDist (Fin k)) P (fun j ω => (Z j ω).2)
    (μ.map Prod.snd) (fun j => by rw [← hlaw j, map_comp_eq]; rfl)
  exact congrArg shannonEntropy this

lemma sc_ent_X : ent (𝔸).P (𝔸).X = shannonEntropy (μ.map Prod.fst) := by
  unfold ent
  have := map_mixture_of_const (ProbDist.uniform : ProbDist (Fin k)) P (fun j ω => (Z j ω).1)
    (μ.map Prod.fst) (fun j => by rw [← hlaw j, map_comp_eq]; rfl)
  exact congrArg shannonEntropy this

omit [NeZero k] in
lemma ent_Zj (hlaw : ∀ j, P.map (Z j) = μ) (j : Fin k) : ent P (Z j) = shannonEntropy μ := by unfold ent; rw [hlaw j]

omit [NeZero k] in
lemma ent_Yj (hlaw : ∀ j, P.map (Z j) = μ) (j : Fin k) : ent P (fun ω => (Z j ω).2) = shannonEntropy (μ.map Prod.snd) := by
  unfold ent; rw [← hlaw j, map_comp_eq]; rfl

omit [NeZero k] in
lemma ent_Xj (hlaw : ∀ j, P.map (Z j) = μ) (j : Fin k) : ent P (fun ω => (Z j ω).1) = shannonEntropy (μ.map Prod.fst) := by
  unfold ent; rw [← hlaw j, map_comp_eq]; rfl

lemma sc_a_zero (hZ : IndepFamily P Z) (c : τ) (h0 : ∀ ω, lev 0 ω = c) (t : Fin m)
    (ht : t.val = 0) : (𝔸).a t = 0 := by
  rw [AuxSeq.a_zero (𝔸) t ht, sc_ent_XY, sc_ent_Y, sc_YV, sc_XYV]
  have hlev : ∀ ω, lev t ω = c := by rw [ht]; exact h0
  have hsum : ∑ j : Fin k, Elev P Z lev (maskB k j) t - ∑ j : Fin k, Elev P Z lev (maskD k j) t =
      (k : ℝ) * (shannonEntropy μ - shannonEntropy (μ.map Prod.snd)) := by
    rw [← Finset.sum_sub_distrib]
    have : ∀ j : Fin k, Elev P Z lev (maskB k j) t - Elev P Z lev (maskD k j) t =
        shannonEntropy μ - shannonEntropy (μ.map Prod.snd) := by
      intro j
      rw [Elev_const _ _ c hlev, Elev_const _ _ c hlev, ent_B_sub_D P Z hZ j, ent_Zj hlaw,
        ent_Yj hlaw]
    simp [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have : (1 / (k : ℝ)) * ∑ j : Fin k, Elev P Z lev (maskB k j) t -
      (1 / (k : ℝ)) * ∑ j : Fin k, Elev P Z lev (maskD k j) t =
      shannonEntropy μ - shannonEntropy (μ.map Prod.snd) := by
    rw [← mul_sub, hsum]; field_simp
  linarith

lemma sc_b_zero (hZ : IndepFamily P Z) (c : τ) (h0 : ∀ ω, lev 0 ω = c) (t : Fin m)
    (ht : t.val = 0) : (𝔸).b t = 0 := by
  rw [AuxSeq.b_zero (𝔸) t ht, sc_ent_XY, sc_ent_X, sc_XV, sc_XYV]
  have hlev : ∀ ω, lev t ω = c := by rw [ht]; exact h0
  have hsum : ∑ j : Fin k, Elev P Z lev (maskB k j) t -
      ∑ j : Fin k, Elev P Z lev (maskD k (j + 1)) t =
      (k : ℝ) * (shannonEntropy μ - shannonEntropy (μ.map Prod.fst)) := by
    rw [← Finset.sum_sub_distrib]
    have : ∀ j : Fin k, Elev P Z lev (maskB k j) t - Elev P Z lev (maskD k (j + 1)) t =
        shannonEntropy μ - shannonEntropy (μ.map Prod.fst) := by
      intro j
      rw [Elev_const _ _ c hlev, Elev_const _ _ c hlev, ent_B_sub_D_succ P Z hZ j, ent_Zj hlaw,
        ent_Xj hlaw]
    simp [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have : (1 / (k : ℝ)) * ∑ j : Fin k, Elev P Z lev (maskB k j) t -
      (1 / (k : ℝ)) * ∑ j : Fin k, Elev P Z lev (maskD k (j + 1)) t =
      shannonEntropy μ - shannonEntropy (μ.map Prod.fst) := by
    rw [← mul_sub, hsum]; field_simp
  linarith

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
