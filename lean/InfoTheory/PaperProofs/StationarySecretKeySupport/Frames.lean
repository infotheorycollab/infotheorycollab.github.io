import InfoTheory.PaperProofs.StationarySecretKeySupport.Inputs

open InfoTheory InfoTheory.Bridge
noncomputable section
namespace InfoTheory.PaperProofs.StationarySecretKey

/-! Round zero announces the initial state. Rounds one through r send the
prescribed packets. The entire local state path and reference word are
recoverable from the resulting views. -/
variable {J : Source} {T : Type} (D : Scheme J T) {r : ℕ}

abbrev Frame := Option (Initial D) ⊕ Fin D.f

def message : (r : ℕ) → RunSpace D r → ℕ → Fin J.m → Frame D :=
  Nat.rec (motive := fun r => RunSpace D r → ℕ → Fin J.m → Frame D)
    (fun w _ i => Sum.inl (startCoin D i w))
    (fun r prev w t i => if t = r+1 then
        Sum.inr (packet D (honest (machine D) r w.1) i) else prev w.1 t i)

theorem earlier_msg (w : RunSpace D (r+1)) (t : ℕ) (ht : t ≤ r) :
    message D (r+1) w t = message D r w.1 t := by
  funext i
  exact ite_eq_right_iff.mpr (fun h => (Nat.ne_of_lt (Nat.lt_succ_of_le ht) h).elim)

theorem final_msg (w : RunSpace D (r+1)) (i : Fin J.m) :
    message D (r+1) w (r+1) i = Sum.inr (packet D (honest (machine D) r w.1) i) :=
  ite_eq_left_iff.mpr (fun h => (h rfl).elim)

def matchingInputs (i : Fin J.m) (w v : RunSpace D r) : Prop :=
  (∀ j, (samples D r w j).1 i = (samples D r v j).1 i) ∧ seedAt D i r w = seedAt D i r v

theorem earlier_inputs (i : Fin J.m) {w v : RunSpace D (r+1)}
    (h : matchingInputs D i w v) : matchingInputs D i (r := r) w.1 v.1 := by
  refine ⟨fun j => ?_,congrArg (@Prod.fst (Seed D r) (Fin D.r)) h.2⟩
  simpa only [samples_earlier] using h.1 j.castSucc

theorem earlier_packets {w v : RunSpace D (r+1)}
    (m : ∀ t ≤ r, message D (r+1) w t = message D (r+1) v t) :
    ∀ t ≤ r, message D r w.1 t = message D r v.1 t := by
  intro t ht
  simpa only [earlier_msg D _ t ht] using m t ht

theorem local_state (i : Fin J.m) (w v : RunSpace D r) (h : matchingInputs D i w v)
    (m : ∀ t ≤ r, message D r w t = message D r v t) :
    honest (machine D) r w i = honest (machine D) r v i := by
  induction r with
  | zero =>
    have e := congrFun (m 0 le_rfl) J.ref
    change Sum.inl (β := Fin D.f) (startCoin D J.ref w) =
      Sum.inl (startCoin D J.ref v) at e
    have d := Sum.inl.inj e
    simp only [startCoin,↓reduceIte] at d
    exact congrArg (fun x : Initial D => x.1 i) (Option.some.inj d)
  | succ r ih =>
    have e := ih w.1 v.1 (earlier_inputs D i h)
      (earlier_packets D fun t ht => m t (by omega))
    have x := h.1 (Fin.last r)
    rw [samples_last,samples_last] at x
    have c : w.2.2 i = v.2.2 i := congrArg (@Prod.snd (Seed D r) (Fin D.r)) h.2
    have z : packet D (honest (machine D) r w.1) = packet D (honest (machine D) r v.1) := by
      funext j
      have a := congrFun (m (r+1) le_rfl) j
      rw [final_msg,final_msg] at a
      exact Sum.inr.inj a
    change D.next i (honest (machine D) r w.1 i) (w.2.1.1 i) (w.2.2 i)
      (packet D (honest (machine D) r w.1)) =
        D.next i (honest (machine D) r v.1 i) (v.2.1.1 i) (v.2.2 i)
          (packet D (honest (machine D) r v.1))
    erw [e,x,c,z]

theorem local_history {L : Type} (i : Fin J.m) (l : Vec J D.s → L)
    (f : Knows (coord D i) l) (w v : RunSpace D r) (h : matchingInputs D i w v)
    (m : ∀ t ≤ r, message D r w t = message D r v t) :
    history (machine D) l r w = history (machine D) l r v := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have x := earlier_inputs D i h
    have z := earlier_packets D (w := w) (v := v) (fun t ht => m t (by omega))
    exact Prod.ext (ih w.1 v.1 x z) (f _ _ (local_state D i w.1 v.1 x z))

theorem message_local (i : Fin J.m) (w v : RunSpace D r) (h : matchingInputs D i w v)
    (t : ℕ) (ht : t ≤ r) (m : ∀ j < t, message D r w j = message D r v j) :
    message D r w t i = message D r v t i := by
  induction r with
  | zero => exact congrArg (@Sum.inl (Option (Initial D)) (Fin D.f)) h.2
  | succ r ih =>
    rcases ht.eq_or_lt with e | e
    · subst t
      rw [final_msg,final_msg]
      exact congrArg (fun s => Sum.inr (D.send i s)) (local_state D i w.1 v.1
        (earlier_inputs D i h) (earlier_packets D (w := w) (v := v)
          (fun j hj => m j (by omega))))
    · have g := Nat.lt_succ_iff.mp e
      rw [earlier_msg _ _ _ g,earlier_msg _ _ _ g]
      apply ih w.1 v.1 (earlier_inputs D i h) g
      intro j hj
      have p : j ≤ r := by omega
      simpa only [earlier_msg D _ j p] using m j hj

def recordE (r : ℕ) := origin r ⊙ observations (machine D) r

theorem wire_record (w v : RunSpace D r) (e : recordE D r w = recordE D r v) :
    (∀ j, (samples D r w j).2 = (samples D r v j).2) ∧
      ∀ t ≤ r, message D r w t = message D r v t := by
  induction r with
  | zero =>
    have h : w = v := e
    subst v
    exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  | succ r ih =>
    have d := Prod.mk.inj e
    have c := Prod.mk.inj d.2
    have p := Prod.mk.inj c.2
    obtain ⟨h,g⟩ := ih w.1 v.1 (Prod.ext d.1 c.1)
    constructor
    · intro j
      induction j using Fin.lastCases with
      | last => rw [samples_last,samples_last]; exact p.1
      | cast j => rw [samples_earlier,samples_earlier]; exact h j
    · intro t ht
      rcases ht.eq_or_lt with z | z
      · subst t
        funext i
        rw [final_msg,final_msg]
        exact congrArg Sum.inr (congrFun p.2 i)
      · have a := Nat.lt_succ_iff.mp z
        rw [earlier_msg _ _ _ a,earlier_msg _ _ _ a]
        exact g _ a

run_cmd do
  for result in #[``earlier_msg,
      ``final_msg,
      ``earlier_inputs,
      ``earlier_packets,
      ``local_state,
      ``local_history,
      ``message_local,
      ``wire_record] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.StationarySecretKey
