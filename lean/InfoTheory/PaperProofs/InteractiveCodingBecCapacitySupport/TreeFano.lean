import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.TreeCond

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-- The designated speaker's bits in the first `2 * (T / 2)` moves. -/
def speakerPath {T : ℕ} (bob : Bool) (p : Fin T → Bool) : Fin (T / 2) → Bool :=
  fun j => p ⟨2 * j.val + (if bob then 1 else 0), by split_ifs <;> omega⟩

private theorem path_eq_of_alice {T : ℕ} (hT : T % 2 = 0)
    (x : TreeInput T 0) (y y' : TreeInput T 1)
    (h : speakerPath true ((treeProtocol T).transcript x y) =
      speakerPath true ((treeProtocol T).transcript x y')) :
    (treeProtocol T).transcript x y = (treeProtocol T).transcript x y' := by
  funext i
  suffices ∀ n (j : Fin T), j.val = n →
      (treeProtocol T).transcript x y j = (treeProtocol T).transcript x y' j from
    this i.val i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro j hj
    by_cases hpar : j.val % 2 = 0
    · rw [(treeProtocol T).transcript_step x y j, (treeProtocol T).transcript_step x y' j]
      simp only [hpar, ite_true]
      congr 1
      funext k
      exact ih k.val (by omega) (Fin.castLE j.isLt.le k) rfl
    · have heq := congrFun h (⟨j.val / 2, by omega⟩ : Fin (T / 2))
      have hind : (⟨2 * (j.val / 2) + 1, by omega⟩ : Fin T) = j := by
        apply Fin.ext
        change 2 * (j.val / 2) + 1 = j.val
        omega
      change (treeProtocol T).transcript x y ⟨2 * (j.val / 2) + 1, _⟩ =
        (treeProtocol T).transcript x y' ⟨2 * (j.val / 2) + 1, _⟩ at heq
      rwa [hind] at heq

private theorem path_eq_of_bob {T : ℕ} (hT : T % 2 = 0)
    (x x' : TreeInput T 0) (y : TreeInput T 1)
    (h : speakerPath false ((treeProtocol T).transcript x y) =
      speakerPath false ((treeProtocol T).transcript x' y)) :
    (treeProtocol T).transcript x y = (treeProtocol T).transcript x' y := by
  funext i
  suffices ∀ n (j : Fin T), j.val = n →
      (treeProtocol T).transcript x y j = (treeProtocol T).transcript x' y j from
    this i.val i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro j hj
    by_cases hpar : j.val % 2 = 0
    · have heq := congrFun h (⟨j.val / 2, by omega⟩ : Fin (T / 2))
      have hind : (⟨2 * (j.val / 2), by omega⟩ : Fin T) = j := by
        apply Fin.ext
        change 2 * (j.val / 2) = j.val
        omega
      change (treeProtocol T).transcript x y ⟨2 * (j.val / 2), _⟩ =
        (treeProtocol T).transcript x' y ⟨2 * (j.val / 2), _⟩ at heq
      rwa [hind] at heq
    · rw [(treeProtocol T).transcript_step x y j, (treeProtocol T).transcript_step x' y j]
      simp only [hpar, ite_false]
      congr 1
      funext k
      exact ih k.val (by omega) (Fin.castLE j.isLt.le k) rfl

private theorem condEntropy_recover {Ω α β γ : Type*}
    [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Nonempty α]
    (law : ProbDist Ω) (a : Ω → α) (view : Ω → β) (project : α → γ)
    (h : ∀ u v, view u = view v → project (a u) = project (a v) → a u = a v) :
    condEntropy (law.map fun w => (a w, view w)) =
      condEntropy (law.map fun w => (project (a w), view w)) := by
  let recover : γ × β → α := fun data =>
    if hex : ∃ w, view w = data.2 ∧ project (a w) = data.1 then
      a (Classical.choose hex)
    else Classical.choice ‹Nonempty α›
  have hr : ∀ w, recover (project (a w), view w) = a w := by
    intro w
    have hex : ∃ v, view v = view w ∧ project (a v) = project (a w) := ⟨w, rfl, rfl⟩
    simp only [recover, dite_eq_left hex]
    exact h _ w (Classical.choose_spec hex).1 (Classical.choose_spec hex).2
  have hproj := condEntropy_det_zero (law.map fun w => (a w, view w)) (project ∘ Prod.fst)
  have hrec := condEntropy_det_zero (law.map fun w => (project (a w), view w)) recover
  have hpair := condEntropy_pair (law.map fun w => (a w, project (a w), view w))
  have hrev := condEntropy_pair (law.map fun w => (project (a w), a w, view w))
  have hswap := condEntropy_map_equiv_fst
    (law.map fun w => ((a w, project (a w)), view w)) (Equiv.prodComm α γ)
  simp only [probDist_map_map, Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk, hr]
    at hproj hrec hpair hrev hswap
  linarith

/-- Error of the decoder after projecting onto the designated speaker's bits. -/
noncomputable def speakerPathError {Ω β : Type*} [Fintype Ω] [Fintype β]
    {T : ℕ} (law : ProbDist Ω) (path : Ω → Fin T → Bool) (view : Ω → β)
    (decode : β → Fin T → Bool) (bob : Bool) : ℝ :=
  distProb law fun w => speakerPath bob (decode (view w)) ≠ speakerPath bob (path w)

private theorem half_path_fano {Ω β : Type*} [Fintype Ω] [Fintype β] {T : ℕ}
    (hT : T % 2 = 0) (law : ProbDist Ω) (path : Ω → Fin T → Bool) (view : Ω → β)
    (decode : β → Fin T → Bool) (bob : Bool)
    (hr : ∀ u v, view u = view v → speakerPath bob (path u) = speakerPath bob (path v) →
      path u = path v) :
    let d := speakerPathError law path view decode bob
    condEntropy (law.map fun w => (path w, view w)) ≤ binaryEntropy d + d * ((T : ℝ) / 2) := by
  dsimp only
  rw [condEntropy_recover law path view (speakerPath bob) hr]
  let joint := law.map fun w => (speakerPath bob (path w), view w)
  let decoder := speakerPath bob ∘ decode
  have hf := Bridge.fano_inequality_card joint decoder
  have he : Bridge.estErrorProb joint decoder = speakerPathError law path view decode bob := by
    unfold speakerPathError distProb Bridge.estErrorProb
    calc
      _ = distExpect joint (fun ab => if decoder ab.2 ≠ ab.1 then 1 else 0) := by
        unfold distExpect
        apply Finset.sum_congr rfl
        intro ab _
        by_cases he : decoder ab.2 = ab.1 <;> simp [he]
      _ = _ := by
        rw [distExpect_map]
        congr 1
        funext w
        dsimp only [decoder, Function.comp_apply]
        by_cases he : speakerPath bob (decode (view w)) = speakerPath bob (path w) <;> simp [he]
  have hc : log2 (Fintype.card (Fin (T / 2) → Bool) : ℝ) = (T : ℝ) / 2 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      log2_two_pow]
    have ht : 2 * (T / 2) = T := by omega
    exact (eq_div_iff (by norm_num)).2 (by exact_mod_cast (mul_comm _ _).trans ht)
  rwa [he, hc] at hf

/-- With Alice's input in her view, only Bob's `T/2` ideal bits enter Fano's bound. -/
theorem half_path_fano_alice {Ω β : Type*} [Fintype Ω] [Fintype β] {T : ℕ}
    (hT : T % 2 = 0) (law : ProbDist Ω) (inputs : Ω → TreeInput T 0 × TreeInput T 1)
    (view : Ω → β) (own : β → TreeInput T 0) (hown : ∀ w, own (view w) = (inputs w).1)
    (decode : β → Fin T → Bool) :
    let path := fun w => (treeProtocol T).transcript (inputs w).1 (inputs w).2
    let d := speakerPathError law path view decode true
    condEntropy (law.map fun w => (path w, view w)) ≤ binaryEntropy d + d * ((T : ℝ) / 2) := by
  apply half_path_fano hT
  intro u v hv hp
  have hi : (inputs u).1 = (inputs v).1 := by rw [← hown u, hv, hown v]
  rw [← hi] at hp ⊢
  exact path_eq_of_alice hT _ _ _ hp

/-- With Bob's input in his view, only Alice's `T/2` ideal bits enter Fano's bound. -/
theorem half_path_fano_bob {Ω β : Type*} [Fintype Ω] [Fintype β] {T : ℕ}
    (hT : T % 2 = 0) (law : ProbDist Ω) (inputs : Ω → TreeInput T 0 × TreeInput T 1)
    (view : Ω → β) (own : β → TreeInput T 1) (hown : ∀ w, own (view w) = (inputs w).2)
    (decode : β → Fin T → Bool) :
    let path := fun w => (treeProtocol T).transcript (inputs w).1 (inputs w).2
    let d := speakerPathError law path view decode false
    condEntropy (law.map fun w => (path w, view w)) ≤ binaryEntropy d + d * ((T : ℝ) / 2) := by
  apply half_path_fano hT
  intro u v hv hp
  have hi : (inputs u).2 = (inputs v).2 := by rw [← hown u, hv, hown v]
  rw [← hi] at hp ⊢
  exact path_eq_of_bob hT _ _ _ hp

theorem speakerPathError_le {Ω β : Type*} [Fintype Ω] [Fintype β] {T : ℕ}
    (law : ProbDist Ω) (path : Ω → Fin T → Bool) (view : Ω → β)
    (decode : β → Fin T → Bool) (bob : Bool) :
    speakerPathError law path view decode bob ≤
      distExpect law (fun w => if decode (view w) = path w then (0 : ℝ) else 1) := by
  unfold speakerPathError distProb
  apply distExpect_mono
  intro w
  by_cases h : decode (view w) = path w
  · simp [h]
  · simp only [h, ite_false]
    split_ifs <;> norm_num

theorem half_path_fano_error_bound {T : ℕ} {d δ : ℝ}
    (hd : 0 ≤ d) (hderr : d ≤ δ) (hδ : δ ≤ 1 / 2) :
    binaryEntropy d + d * ((T : ℝ) / 2) ≤ binaryEntropy δ + δ * ((T : ℝ) / 2) :=
  add_le_add
    (binaryEntropy_strictMonoOn.monotoneOn ⟨hd, hderr.trans hδ⟩ ⟨hd.trans hderr, hδ⟩ hderr)
    (mul_le_mul_of_nonneg_right hderr (by positivity))

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
