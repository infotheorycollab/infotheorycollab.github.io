import InfoTheory.PaperProofs.StationarySecretKeySupport.Simulation

open InfoTheory InfoTheory.Bridge
noncomputable section
namespace InfoTheory.PaperProofs.StationarySecretKey

/-! Parallel independent runs, then a single public reconciliation message.
The eavesdropper sees all public packets and all samples in the tail. -/

variable {J : Source} {T : Type} (D : Scheme J T) {k r d : ℕ}

abbrev SideWords (k r : ℕ) := Fin k → Tape Unit (Fin D.s) r
abbrev Code (k r : ℕ) := Binning (Fin J.m) (Fin k → Tape Unit T r) (SideWords D k r)
def rawWords (k r : ℕ) := copies k (keys (machine D) r)
def sideWords (k r : ℕ) (i : Fin J.m) := copies k (history (machine D) (coord D i) r)

variable (C : Code D k r)

def announce (x : Fin k → RunSpace D r) := C.pub (rawWords D k r x)
def secret (x : Fin k → RunSpace D r) := C.key (rawWords D k r x)
def answer (i : Fin J.m) (x : Fin k → RunSpace D r) :=
  C.get i (announce D C x) (sideWords D k r i x)

abbrev SymbolType := (Fin k → Frame D) ⊕ Option (Fin C.m)
abbrev WidthOf := Fintype.card (SymbolType D C)

def sendAll (t : ℕ) (x : Many D k r d) (i : Fin J.m) : Fin (WidthOf D C) :=
  Fintype.equivFin (SymbolType D C)
    (if t ≤ r then Sum.inl fun j => message D r (x.1 j) t i
     else Sum.inr (if i = J.ref then some (announce D C x.1) else none))

theorem private_same (i : Fin J.m) (x y : Many D k r d)
    (h : observed (concatenation D) i x = observed (concatenation D) i y)
    (e : seeds D x i = seeds D y i) (a : Fin k) :
    matchingInputs D i (x.1 a) (y.1 a) := by
  refine ⟨fun j => ?_,seed_eq _ _ _ _ e a⟩
  simpa only [observed,position] using congrFun h (Fin.castAdd d (finProdFinEquiv (a,j)))

theorem extract_msg (x y : Many D k r d) (a : Fin k) (t : ℕ) (ht : t ≤ r)
    (p : sendAll D C t x = sendAll D C t y) :
    message D r (x.1 a) t = message D r (y.1 a) t := by
  funext i
  have e := congrFun p i
  simp only [sendAll,ht,↓reduceIte,Equiv.apply_eq_iff_eq,Sum.inl.injEq] at e
  exact congrFun e a

theorem causal_all (t : ℕ) (ht : t < r+2) (i : Fin J.m) (x y : Many D k r d)
    (h : observed (concatenation D) i x = observed (concatenation D) i y)
    (e : seeds D x i = seeds D y i)
    (p : ∀ j < t, sendAll D C j x = sendAll D C j y) :
    sendAll D C t x i = sendAll D C t y i := by
  have l := private_same D i x y h e
  by_cases u : t ≤ r
  · simp only [sendAll,u,↓reduceIte,Equiv.apply_eq_iff_eq,Sum.inl.injEq]
    funext a
    exact message_local D i _ _ (l a) t u
      (fun j hj => extract_msg D C x y a j (by omega) (p j hj))
  · by_cases g : i = J.ref
    · subst i
      have f : rawWords D k r x.1 = rawWords D k r y.1 := by
        funext a
        exact local_history D J.ref (machine D).emit
          (fun _ _ z => congrArg D.readout z) _ _ (l a)
          (fun j hj => extract_msg D C x y a j hj (p j (by omega)))
      simp [sendAll,u,announce,f]
    · simp [sendAll,u,g]

theorem local_answer (i : Fin J.m) (x y : Many D k r d)
    (h : observed (concatenation D) i x = observed (concatenation D) i y)
    (e : seeds D x i = seeds D y i)
    (p : ∀ j < r+2, sendAll D C j x = sendAll D C j y) :
    answer D C i x.1 = answer D C i y.1 := by
  have z := congrFun (p (r+1) (by omega)) J.ref
  simp [sendAll] at z
  have a : sideWords D k r i x.1 = sideWords D k r i y.1 := by
    funext j
    exact local_history D i (coord D i) (fun _ _ g => g) _ _ (private_same D i x y h e j)
      (fun t ht => extract_msg D C x y j t ht (p t (by omega)))
  rw [answer,answer,a,z]

def experiment (d : ℕ) : Script J (k*r+d) (Alphabet D k r) C.l (WidthOf D C) (Many D k r d) where
  p := manyLaw D k r d
  hk := C.kl
  hf := Fintype.card_pos_iff.mpr ⟨Sum.inr none⟩
  src := concatenation D
  seed := seeds D
  coins := privateLaw D k r
  inputs := independent_inputs D k r d
  rounds := r+2
  msg := sendAll D C
  target := liftPast (secret D C)
  out i := liftPast (answer D C i)
  causal := causal_all D C
  localOut := local_answer D C

def allEve (k r : ℕ) := copies k (recordE D r)

theorem see_sources (x y : Many D k r d)
    (h : allEve D k r x.1 = allEve D k r y.1) (e : x.2 = y.2) :
    heard (concatenation D) x = heard (concatenation D) y := by
  funext j
  induction j using Fin.addCases with
  | left i =>
    let z := finProdFinEquiv.symm i
    have t := (wire_record D _ _ (congrFun h z.1)).1 z.2
    simpa only [heard,concatenation,Fin.append_left] using t
  | right i => simp [heard,concatenation,Fin.append_right,e]

theorem see_messages (x y : Many D k r d)
    (h : allEve D k r x.1 = allEve D k r y.1) (g : announce D C x.1 = announce D C y.1)
    (t : ℕ) : sendAll D C t x = sendAll D C t y := by
  funext i
  by_cases p : t ≤ r
  · simp only [sendAll,p,↓reduceIte,Equiv.apply_eq_iff_eq,Sum.inl.injEq]
    funext a
    exact congrFun ((wire_record D _ _ (congrFun h a)).2 t p) i
  · simp [sendAll,p,g]

theorem see_all (d : ℕ) :
    Knows (liftPast (announce D C ⊙ allEve D k r) ⊙ Prod.snd)
      (heard (experiment D C d).src ⊙ recordAt (experiment D C d) (experiment D C d).rounds) := by
  intro x y e
  simp only [pair,liftPast,Function.comp_apply,Prod.mk.injEq] at e
  exact Prod.ext (see_sources D x y e.1.2 e.2)
    (funext fun t => see_messages D C x y e.1.2 e.1.1 t.val)


theorem realize_runs {R δ rate : ℝ} (d : ℕ)
    (good : Meets (iidDist (pathLaw (machine D) r) k) (rawWords D k r)
      (allEve D k r) (sideWords D k r) J.active rate δ C)
    (h : ((k*r+d : ℕ) : ℝ)*(R-δ) ≤ rate) :
    ∃ B : Block J (k*r+d), Good B R δ := by
  refine ⟨compileCode (experiment D C d),compile_good _ _ (see_all D C d) (h.trans good.1) ?_ ?_⟩
  · have t := HC_independent (iidDist (pathLaw (machine D) r) k) (iidDist J.P d)
      (secret D C) (announce D C ⊙ allEve D k r)
    exact (sub_le_sub_left t.ge (log2 C.l)).trans good.2.1
  · intro i hi
    exact (err_old (iidDist (pathLaw (machine D) r) k) (iidDist J.P d)
      (secret D C) (answer D C i)).le.trans (good.2.2 i hi)

/-- The finite experiment can be repeated a whole number of times at every
sufficiently large blocklength. The unused samples still go to Eve. -/
theorem finite_coding (J : Source) : FiniteRunCoding J := by
  intro T ft D r hr R hR hg
  refine ⟨hR.le,?_⟩
  intro δ hd
  have hp : 0 < (r:ℝ)*R := mul_pos (by positivity) hR
  have u := reconciliation (pathLaw (machine D) r) (keys (machine D) r)
    (recordE D r) (fun i => history (machine D) (coord D i) r)
    J.active ⟨J.ref,J.href⟩ hp hd hg
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp u
  obtain ⟨M,hM⟩ := exists_nat_gt (R / δ)
  refine ⟨max N M * r, ?_⟩
  intro n hn
  let k := n / r
  let d := n % r
  have h : max N M ≤ k := (Nat.le_div_iff_mul_le hr).mpr hn
  obtain ⟨C,g⟩ := hN k ((le_max_left _ _).trans h)
  have hk : R ≤ (k:ℝ)*δ := ((div_lt_iff₀ hd).mp (hM.trans_le (by exact_mod_cast (le_max_right _ _).trans h : (M:ℝ) ≤ k))).le
  have hrem : (d:ℝ) ≤ r := by exact_mod_cast (Nat.mod_lt n hr).le
  have e : k*r+d = n := by unfold k d; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have b : ((k*r+d:ℕ):ℝ)*(R-δ) ≤ (k:ℝ)*((r:ℝ)*R) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hrem hR.le,mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg r),mul_nonneg (Nat.cast_nonneg d) hd.le]
  have w := realize_runs D C d g b
  rwa [e] at w

run_cmd do
  for result in #[``private_same,
      ``extract_msg,
      ``causal_all,
      ``local_answer,
      ``see_sources,
      ``see_messages,
      ``see_all,
      ``realize_runs,
      ``finite_coding] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.StationarySecretKey
