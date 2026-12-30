import InfoTheory.PaperProofs.StationarySecretKeySupport.Records

open InfoTheory InfoTheory.Bridge
noncomputable section
namespace InfoTheory.PaperProofs.StationarySecretKey

/-! Implement the records by actual local maps. `fit` extends a function
defined on the attainable inputs to the whole alphabet. -/

open Classical in
def fit {A X Y : Type} (f : A → X) (g : A → Y) (fallback : Y) (x : X) : Y :=
  if h : ∃ a, f a = x then g h.choose else fallback

theorem fit_apply {A X Y : Type} {f : A → X} {g : A → Y} (fallback : Y)
    (h : Knows f g) (v : A) : fit f g fallback (f v) = g v := by
  classical
  have e : ∃ a, f a = f v := ⟨v,rfl⟩
  simp only [fit,e,↓reduceDIte]
  exact h _ _ e.choose_spec

def blank {V : Type} [Fintype V] : Fin (Bits V) := by
  classical
  exact Fintype.equivFin _ (fun _ : V => false)

variable {J : Source} {n b : ℕ} (B : Block J n) (hn : 0 < n)

abbrev Width (b : ℕ) := Fintype.card (Fin b → Option (Fin B.f))
abbrev Reg (b : ℕ) := Fin (Bits (Point B b))

def outBox (x : Point B b) (i : Fin J.m) : Fin (Width B b) :=
  Fintype.equivFin _ (talk B x.1.val x.2 i)

theorem box_eq (k : Phase B b) (w v : Deck B b) :
    outBox B (k,w) = outBox B (k,v) ↔ talk B k.val w = talk B k.val v := by
  simp only [outBox,funext_iff,Equiv.apply_eq_iff_eq]

def rawOutput (x : Point B b) : Fin b → Fin B.k :=
  if x.1 = Fin.last _ then outs B J.ref x.2 else fun _ => ⟨0,B.hk⟩

def movePoint (x : Point B b) (u : Input B) : Point B b :=
  (finRotate _ x.1, freshDeck B x.1.val x.2 u)

theorem rotate_last : finRotate (n*b+B.rounds+1) (Fin.last _) = 0 := by
  rw [finRotate_apply,Fin.last_add_one]

theorem rotate_step (k : Phase B b) (h : k ≠ Fin.last _) :
    (finRotate _ k).val = k.val+1 := by
  rw [finRotate_apply,Fin.val_add_one]
  simp [h]

theorem before_last (k : Phase B b) (h : k ≠ Fin.last _) :
    k.val < n*b+B.rounds := by
  have e : k.val ≠ n*b+B.rounds := fun t => h (Fin.ext t)
  omega

def terminalIn (i : Fin J.m) (p : Point B b × Input B) :=
  (localTag B hn i p.1,p.2.1.1 i,p.2.2 i,outBox B p.1)
def observerIn (p : Point B b × Input B) := (wireTag B p.1,p.2.1.2,outBox B p.1)

theorem send_ok (i : Fin J.m) :
    Knows (localTag (b := b) B hn i) (fun x => outBox B x i) := by
  rintro ⟨s,w⟩ ⟨t,v⟩ h
  obtain ⟨rfl,d⟩ := (local_tag B hn i (s,w) (t,v)).mp h
  exact congrArg (Fintype.equivFin _) (local_sends B hn i d)

theorem read_ok :
    Knows (localTag (b := b) B hn J.ref) (rawOutput B) := by
  rintro ⟨s,w⟩ ⟨t,v⟩ h
  have e := (local_tag B hn J.ref (s,w) (t,v)).mp h
  dsimp only at e
  obtain ⟨rfl,d⟩ := e
  by_cases g : s = Fin.last _
  · subst s
    simpa only [rawOutput,↓reduceIte] using local_reads B hn J.ref d
  · simp [rawOutput,g]

theorem terminal_ok (i : Fin J.m) :
    Knows (terminalIn (b := b) B hn i) (fun p => localTag B hn i (movePoint B p.1 p.2)) := by
  rintro ⟨⟨s,w⟩,u⟩ ⟨⟨t,v⟩,z⟩ h
  simp only [terminalIn,Prod.mk.injEq,local_tag] at h
  obtain ⟨⟨rfl,d⟩,x,c,g⟩ := h
  rw [local_tag]
  refine ⟨rfl,?_⟩
  by_cases e : s = Fin.last _
  · subst s
    simp only [movePoint,rotate_last,Fin.val_zero]
    exact local_empty B hn _ _ _
  · simp only [movePoint,rotate_step B s e]
    exact local_step B hn i _ _ _ _ _ d ((box_eq B _ _ _).mp g) x c

theorem observer_ok :
    Knows (observerIn (b := b) B) (fun p => wireTag B (movePoint B p.1 p.2)) := by
  rintro ⟨⟨s,w⟩,u⟩ ⟨⟨t,v⟩,z⟩ h
  simp only [observerIn,Prod.mk.injEq,wire_tag] at h
  obtain ⟨⟨rfl,d⟩,x,g⟩ := h
  rw [wire_tag]
  refine ⟨rfl,?_⟩
  by_cases e : s = Fin.last _
  · subst s
    simp only [movePoint,rotate_last,Fin.val_zero]
    exact wire_empty B _ _
  · simp only [movePoint,rotate_step B s e]
    exact (wire_step B _ _ _ _ _ (before_last B s e)).mpr ⟨d,x,(box_eq B _ _ _).mp g⟩

def fillPoint (r : Point B b) := (fun i => localTag B hn i r, wireTag B r)
def embed (x : Phase B b × Snapshot B b) : Point B b := (x.1, trim B x.2)
def fillBatch (x : Phase B b × Snapshot B b) := fillPoint B hn (embed B x)

def hardware (b : ℕ) : Scheme J (Fin b → Fin B.k) where
  s := Bits (Point B b)
  e := Bits (Point B b)
  r := B.r
  f := Width B b
  init := (ProbDist.uniform.prod (snapshots B b)).map (fillBatch B hn)
  coins := B.coins
  send i := fit (localTag B hn i) (fun x => outBox B x i) (Fintype.equivFin _ (fun _ => none))
  readout := fit (localTag B hn J.ref) (rawOutput B) (fun _ => ⟨0,B.hk⟩)
  next i l x r f := fit (terminalIn B hn i)
    (fun p => localTag B hn i (movePoint B p.1 p.2)) blank (l,x,r,f)
  retain l z f := fit (observerIn B)
    (fun p => wireTag B (movePoint B p.1 p.2)) blank (l,z,f)

theorem packet_ok (a : Point B b) :
    packet (hardware B hn b) (fillPoint B hn a).1 = outBox B a := by
  funext i
  exact fit_apply _ (send_ok B hn i) a

theorem emit_ok (a : Point B b) :
    (machine (hardware B hn b)).emit (fillPoint B hn a).1 = rawOutput B a :=
  fit_apply _ (read_ok B hn) a

theorem advance_ok (a : Point B b) (u : Input B) :
    advance (machine (hardware B hn b)) (fillPoint B hn a,u) =
      fillPoint B hn (movePoint B a u) := by
  apply Prod.ext
  · funext i
    change (hardware B hn b).next i _ _ _ (packet (hardware B hn b) (fillPoint B hn a).1) = _
    rw [packet_ok]
    exact fit_apply _ (terminal_ok B hn i) (a,u)
  · change (hardware B hn b).retain _ _ (packet (hardware B hn b) (fillPoint B hn a).1) = _
    rw [packet_ok]
    exact fit_apply _ (observer_ok B) (a,u)

run_cmd do
  for result in #[``fit_apply,
      ``box_eq,
      ``rotate_last,
      ``rotate_step,
      ``before_last,
      ``send_ok,
      ``read_ok,
      ``terminal_ok,
      ``observer_ok,
      ``packet_ok,
      ``emit_ok,
      ``advance_ok] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.StationarySecretKey
