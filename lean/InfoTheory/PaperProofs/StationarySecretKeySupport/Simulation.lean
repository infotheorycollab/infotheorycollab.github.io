import InfoTheory.PaperProofs.StationarySecretKeySupport.Frames
import InfoTheory.PaperProofs.StationarySecretKeySupport.Reconcile

open InfoTheory InfoTheory.Bridge
noncomputable section
namespace InfoTheory.PaperProofs.StationarySecretKey

/-! Compile causal data on an arbitrary probability space into the exact
finite protocol of the operational definition. -/

variable {J : Source} {Ω : Type} [Fintype Ω] {n r k f : ℕ}

def observed (src : Ω → Fin n → Letter J) (i : Fin J.m) (w : Ω) (j : Fin n) :=
  (src w j).1 i

def heard (src : Ω → Fin n → Letter J) (w : Ω) (j : Fin n) := (src w j).2

structure Script (J : Source) (n r k f : ℕ) (Ω : Type) [Fintype Ω] where
  p : ProbDist Ω
  hk : 0 < k
  hf : 0 < f
  src : Ω → Fin n → Letter J
  seed : Ω → Vec J r
  coins : Fin J.m → ProbDist (Fin r)
  inputs : p.map (src ⊙ seed) = (iidDist J.P n).prod (piProdDist coins)
  rounds : ℕ
  msg : ℕ → Ω → Vec J f
  target : Ω → Fin k
  out : Fin J.m → Ω → Fin k
  causal : ∀ t < rounds, ∀ i w v, observed src i w = observed src i v → seed w i = seed v i →
    (∀ j < t, msg j w = msg j v) → msg t w i = msg t v i
  localOut : ∀ i w v, observed src i w = observed src i v → seed w i = seed v i →
    (∀ j < rounds, msg j w = msg j v) → out i w = out i v

variable (S : Script J n r k f Ω)

def recordAt (t : ℕ) (w : Ω) (j : Fin t) := S.msg j.val w

def node (t : ℕ) (i : Fin J.m) (w : Ω) :=
  (observed S.src i w, S.seed w i, recordAt S t w)

theorem actions (t : ℕ) (ht : t < S.rounds) (i : Fin J.m) :
    Knows (node S t i) (fun w => S.msg t w i) := by
  intro w v h
  simp only [node, Prod.mk.injEq] at h
  exact S.causal t ht i w v h.1 h.2.1 (fun j hj => congrFun h.2.2 ⟨j,hj⟩)

theorem decisions (i : Fin J.m) : Knows (node S S.rounds i) (S.out i) := by
  intro w v h
  simp only [node, Prod.mk.injEq] at h
  exact S.localOut i w v h.1 h.2.1 (fun j hj => congrFun h.2.2 ⟨j,hj⟩)

def toTrial (w : Ω) : Trials J n r k := ((S.src w,S.seed w),S.target w)

def compileCode : Block J n where
  r := r
  k := k
  f := f
  hk := S.hk
  rounds := S.rounds
  coins := S.coins
  send t i x c g := fit (node S t i) (fun w => S.msg t w i) ⟨0,S.hf⟩ (x,c,g)
  decode i x c g := fit (node S S.rounds i) (S.out i) ⟨0,S.hk⟩ (x,c,g)
  trial := S.p.map (toTrial S)
  marginal := by rw [map_comp_eq]; exact S.inputs

theorem exact_messages (w : Ω) (t : ℕ) (h : t ≤ S.rounds) :
    transcript (compileCode S) (toTrial S w) t = recordAt S t w := by
  induction t with
  | zero => exact funext fun i => Fin.elim0 i
  | succ t ih =>
    have g := ih (by omega)
    rw [transcript,g]
    funext j
    by_cases e : j.val < t
    · simp only [e,↓reduceDIte]
      rfl
    · have u : j.val = t := by omega
      simp only [e,↓reduceDIte]
      change _ = S.msg j.val w
      rw [u]
      funext i
      exact fit_apply _ (actions S t h i) w

theorem exact_decisions (i : Fin J.m) :
    estimate (compileCode S) i ∘ toTrial S = S.out i := by
  funext w
  change (compileCode S).decode i _ _ (transcript (compileCode S) (toTrial S w) S.rounds) = _
  rw [exact_messages _ _ _ le_rfl]
  exact fit_apply _ (decisions S i) w

theorem exact_eve : eve (compileCode S) ∘ toTrial S =
    (heard S.src ⊙ recordAt S S.rounds) := by
  funext w
  exact Prod.ext rfl (exact_messages S w _ le_rfl)

theorem compile_good {V : Type} [Fintype V] (view : Ω → V)
    (exposed : Knows view (heard S.src ⊙ recordAt S S.rounds)) {R δ : ℝ}
    (rate : (n : ℝ)*(R-δ) ≤ log2 k)
    (safe : log2 k - HC S.p S.target view ≤ δ)
    (success : ∀ i ∈ J.active, err S.p S.target (S.out i) ≤ δ) :
    Good (compileCode S) R δ := by
  refine ⟨rate,?_,?_⟩
  · change log2 k - HC (S.p.map (toTrial S)) Prod.snd (eve (compileCode S)) ≤ δ
    erw [← HC_transport,exact_eve]
    exact (sub_le_sub_left (HC_mono S.p S.target exposed) _).trans safe
  · intro i hi
    change err (S.p.map (toTrial S)) Prod.snd (estimate (compileCode S) i) ≤ δ
    erw [err_lift,exact_decisions]
    exact success i hi

run_cmd do
  for result in #[``actions,
      ``decisions,
      ``exact_messages,
      ``exact_decisions,
      ``exact_eve,
      ``compile_good] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.StationarySecretKey
