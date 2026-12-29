import Std

#guard Lean.versionString == "4.36.0"

/- Yuanhongde Wang. Finite obstruction to flat least-model representation. -/
namespace Propagation

abbrev Rel := Nat → Nat → Prop
abbrev Pred := Nat → Prop

-- Bounded domains 0,...,n.  A trial update at the unknown interpretation.
def trueBody (n : Nat) (T : Pred) (_x : Nat) : Prop := ∀ y, y ≤ n → T y
def falseBody (n : Nat) (E : Rel) (F : Pred) (x : Nat) : Prop :=
  ∃ y, y ≤ n ∧ E x y ∧ F y

def trial (n : Nat) (E : Rel) (F : Pred) : Prop :=
  ∀ x, F x → x ≤ n ∧ falseBody n E F x
def live (n : Nat) (E : Rel) (x : Nat) : Prop := ∃ F, trial n E F ∧ F x

theorem greatestTrial (n : Nat) (E : Rel) : trial n E (live n E) := by
  rintro x ⟨F,h,hx⟩
  obtain ⟨b,y,hy,e,fy⟩ := h x hx
  exact ⟨b,y,hy,e,F,h,fy⟩

theorem noTrue (n x : Nat) : ¬ trueBody n (fun _ => False) x :=
  fun h => h 0 (Nat.zero_le n)

theorem terminal (n : Nat) (E : Rel) (U : Pred)
    (fresh : ∀ x, U x → ¬ live n E x)
    (ok : ∀ x, U x → x ≤ n ∧ falseBody n E (fun y => live n E y ∨ U y) x) :
    ∀ x, ¬ U x := by
  have h : trial n E (fun y => live n E y ∨ U y) := by
    rintro x (hx|hx)
    · obtain ⟨b,y,hy,e,fy⟩ := greatestTrial n E x hx
      exact ⟨b,y,hy,e,.inl fy⟩
    · exact ok x hx
  exact fun x hx => fresh x hx ⟨_,h,.inr hx⟩

-- Only the P-false and Q-true rails can grow on these inputs.
structure Pair where
  pf : Pred
  qt : Pred

def initial : Pair := ⟨fun _ => False, fun _ => False⟩
def defineP (n : Nat) (E : Rel) (s : Pair) : Pair :=
  ⟨fun x => s.pf x ∨ live n E x, s.qt⟩
def inferQ (s : Pair) : Pair := ⟨s.pf, fun x => s.qt x ∨ s.pf x⟩
def le (s t : Pair) := (∀ x, s.pf x → t.pf x) ∧ (∀ x, s.qt x → t.qt x)
def closed (n : Nat) (E : Rel) (s : Pair) :=
  le (defineP n E s) s ∧ le (inferQ s) s
def output (n : Nat) (E : Rel) := inferQ (defineP n E initial)

theorem closure (n : Nat) (E : Rel) :
    closed n E (output n E) ∧ ∀ s, closed n E s → le (output n E) s := by
  constructor
  · simp [closed,le,output,initial,defineP,inferQ]
  · intro s h
    have a : ∀ x, live n E x → s.pf x := fun x hx => h.1.1 x (.inr hx)
    have b : ∀ x, s.pf x → s.qt x := fun x hx => h.2.2 x (.inr hx)
    simp only [le,output,initial,defineP,inferQ,false_or]
    exact ⟨a,fun x hx => b x (a x hx)⟩

def jump (n x y : Nat) : Prop := y = x + 2 ∨ (x = n ∧ y = 0)

theorem evenLive (m : Nat) : live (2*m) (jump (2*m)) 0 := by
  refine ⟨fun x => x ≤ 2*m ∧ x%2 = 0, ?_, by dsimp; omega⟩
  rintro x ⟨h,e⟩
  refine ⟨h,?_⟩
  by_cases t : x = 2*m
  · exact ⟨0,by omega,.inr ⟨t,rfl⟩,by omega,rfl⟩
  · exact ⟨x+2,by omega,.inl rfl,by omega,by omega⟩

theorem oddDead (m x : Nat) : ¬ live (2*m+1) (jump (2*m+1)) x := by
  rintro ⟨F,h,hx⟩
  have descend : ∀ a, F a → ∃ b, F b ∧
      (if b%2 = 0 then 0 else 2*m+2) + (2*m+1-b) <
      (if a%2 = 0 then 0 else 2*m+2) + (2*m+1-a) := by
    intro a ha
    obtain ⟨_,b,hb,e,fb⟩ := h a ha
    refine ⟨b,fb,?_⟩
    unfold jump at e
    split <;> split <;> omega
  let rank := fun a => (if a%2 = 0 then 0 else 2*m+2) + (2*m+1-a)
  have d : ∀ k a, rank a ≤ k → ¬ F a := by
    intro k
    induction k with
    | zero =>
      intro a r ha
      obtain ⟨b,_,l⟩ := descend a ha
      change rank b < rank a at l
      omega
    | succ k ih =>
      intro a r ha
      obtain ⟨b,fb,l⟩ := descend a ha
      change rank b < rank a at l
      exact ih b (by omega) fb
  exact d _ x (Nat.le_refl _) hx

theorem evenChanges (m : Nat) : ¬ le (output (2*m) (jump (2*m))) initial :=
  fun h => h.1 0 (.inr (evenLive m))
theorem oddFixed (m : Nat) : le (output (2*m+1) (jump (2*m+1))) initial := by
  simp [le,output,initial,inferQ,defineP,oddDead]

-- Truncated signed distances, including both endpoints.
def Near (d x y u v : Nat) : Prop :=
  x+v = u+y ∨ (x+d ≤ y ∧ u+d ≤ v) ∨ (y+d ≤ x ∧ v+d ≤ u)

theorem shrink {d t x y u v : Nat} (l : t ≤ d) (h : Near d x y u v) :
    Near t x y u v := by unfold Near at *; omega

abbrev Env := Nat → Nat
def Align (d : Nat) (a b : Env) := ∀ i j, Near d (a i) (a j) (b i) (b j)

theorem greatestBelow (p : Pred) (x : Nat) (z : p 0) :
    ∃ j, p j ∧ j ≤ x ∧ ∀ i, p i → i ≤ x → i ≤ j := by
  induction x with
  | zero => exact ⟨0,z,by omega,by intros; omega⟩
  | succ x ih =>
    by_cases e : p (x+1)
    · exact ⟨x+1,e,by omega,by intros; omega⟩
    obtain ⟨j,h,b,r⟩ := ih
    refine ⟨j,h,by omega,?_⟩
    intro i hi l
    exact r i hi (by have : i ≠ x+1 := fun he => e (he ▸ hi); omega)

theorem extend {a b : Env} {d n m : Nat} (h : Align (d+d) a b)
    (a0 : a 0 = 0) (b0 : b 0 = 0) (an : a 1 = n) (bm : b 1 = m)
    (pos : 0 < d) (x : Nat) (hx : x ≤ n) :
    ∃ y, y ≤ m ∧ ∀ i, Near d (a i) x (b i) y := by
  by_cases e : ∃ j, a j < x+d ∧ x < a j+d
  · obtain ⟨j,l,r⟩ := e
    have low := h 0 j
    have high := h j 1
    unfold Near at low high
    refine ⟨b j+x-a j, by omega, ?_⟩
    intro i
    have hi := h i j
    unfold Near at hi ⊢
    omega
  · have sep : ∀ i, a i < x+d → a i+d ≤ x := fun i hi => Nat.le_of_not_gt (fun ht => e ⟨i,hi,ht⟩)
    obtain ⟨k,⟨j,rfl⟩,l,best⟩ :=
      greatestBelow (fun k => ∃ j, a j = k) x ⟨0,a0⟩
    have gap : a j+d ≤ x := by specialize sep j; omega
    have right : x+d ≤ n := by specialize sep 1; omega
    have high := h j 1
    unfold Near at high
    refine ⟨b j+d, by omega, ?_⟩
    intro i
    have t := h i j
    unfold Near at t ⊢
    by_cases c : a i ≤ x
    · have v := best (a i) ⟨i,rfl⟩ c
      omega
    · specialize sep i
      omega

def pad (n : Nat) (f : Env) : Env
  | 0 => 0
  | 1 => n
  | i+2 => f i

def put (f : Env) (x : Nat) : Env
  | 0 => x
  | i+1 => f i

theorem flipped {a b : Env} {d : Nat} (h : Align d a b) : Align d b a := by
  intro i j
  have r := h i j
  unfold Near at *
  omega

theorem addPoint {n m d : Nat} {f g : Env}
    (h : Align (d+d) (pad n f) (pad m g)) (pos : 0 < d)
    (x : Nat) (hx : x ≤ n) :
    ∃ y, y ≤ m ∧ Align d (pad n (put f x)) (pad m (put g y)) := by
  obtain ⟨y,hy,matchY⟩ := extend (n:=n) (m:=m) h rfl rfl rfl rfl pos x hx
  let A := pad n (put f x)
  let B := pad m (put g y)
  have casesAt : ∀ i, (A i = x ∧ B i = y) ∨
      ∃ j, A i = pad n f j ∧ B i = pad m g j := by
    intro i
    cases i with
    | zero => exact .inr ⟨0,rfl,rfl⟩
    | succ i =>
      cases i with
      | zero => exact .inr ⟨1,rfl,rfl⟩
      | succ i =>
        cases i with
        | zero => exact .inl ⟨rfl,rfl⟩
        | succ i => exact .inr ⟨i+2,rfl,rfl⟩
  refine ⟨y,hy,?_⟩
  intro i j
  change Near d (A i) (A j) (B i) (B j)
  rcases casesAt i with ⟨ai,bi⟩|⟨u,ai,bi⟩ <;>
    rcases casesAt j with ⟨aj,bj⟩|⟨v,aj,bj⟩ <;> rw [ai,bi,aj,bj]
  · exact .inl (Nat.add_comm _ _)
  · have hv := matchY v
    unfold Near at *
    omega
  · exact matchY u
  · exact shrink (by omega) (h u v)

-- Relation symbols of the signed signature. Existentials bind index zero.
structure Data where
  et : Rel
  ef : Rel
  pt : Pred
  pf : Pred
  qt : Pred
  qf : Pred

def seed (E : Rel) : Data :=
  ⟨E,fun _ _ => False,fun _ => False,initial.pf,initial.qt,fun _ => False⟩
def result (n : Nat) (E : Rel) : Data :=
  { seed E with pf := (output n E).pf, qt := (output n E).qt }

inductive Form where
  | eq (i j : Nat)
  | et (i j : Nat)
  | ef (i j : Nat)
  | pt (i : Nat)
  | pf (i : Nat)
  | qt (i : Nat)
  | qf (i : Nat)
  | neg (a : Form)
  | both (a b : Form)
  | ex (a : Form)

def sat (n : Nat) (s : Data) (f : Env) : Form → Prop
  | .eq i j => f i = f j
  | .et i j => s.et (f i) (f j)
  | .ef i j => s.ef (f i) (f j)
  | .pt i => s.pt (f i)
  | .pf i => s.pf (f i)
  | .qt i => s.qt (f i)
  | .qf i => s.qf (f i)
  | .neg a => ¬ sat n s f a
  | .both a b => sat n s f a ∧ sat n s f b
  | .ex a => ∃ x, x ≤ n ∧ sat n s (put f x) a

def width : Form → Nat
  | .ex a => width a + width a
  | .neg a => width a
  | .both a b => max (width a) (width b)
  | _ => 3

theorem width_pos (p : Form) : 0 < width p := by
  induction p <;> simp only [width] <;> omega

theorem matchJump {n m d : Nat} {f g : Env}
    (h : Align d (pad n f) (pad m g)) (hd : 3 ≤ d) (i j : Nat) :
    jump n (f i) (f j) ↔ jump m (g i) (g j) := by
  have a := h (i+2) (j+2)
  have b := h (i+2) 1
  have c := h (j+2) 0
  simp only [pad,Near] at a b c
  unfold jump
  omega

theorem transfer (p : Form) {n m : Nat} {f g : Env}
    (h : Align (width p) (pad n f) (pad m g)) :
    sat n (seed (jump n)) f p ↔ sat m (seed (jump m)) g p := by
  induction p generalizing n m f g with
  | eq i j =>
    have a := h (i+2) (j+2)
    simp only [width,pad,Near] at a
    simp only [sat]
    omega
  | et i j => exact matchJump h (by simp [width]) i j
  | ef | pt | pf | qt | qf => exact Iff.rfl
  | neg p ih => exact not_congr (ih h)
  | both a b ia ib =>
    exact and_congr (ia (fun i j => shrink (Nat.le_max_left _ _) (h i j)))
      (ib (fun i j => shrink (Nat.le_max_right _ _) (h i j)))
  | ex p ih =>
    simp only [sat]
    constructor
    · rintro ⟨x,hx,e⟩
      obtain ⟨y,hy,u⟩ := addPoint (d:=width p) h (width_pos p) x hx
      exact ⟨y,hy,(ih u).mp e⟩
    · rintro ⟨y,hy,e⟩
      obtain ⟨x,hx,u⟩ := addPoint (d:=width p) (flipped h) (width_pos p) y hy
      exact ⟨x,hx,(ih u).mp e⟩

def models (n : Nat) (s : Data) (p : Form) := sat n s (fun _ => 0) p

theorem agree (p : Form) (n m : Nat) (hn : width p ≤ n) (hm : width p ≤ m) :
    models n (seed (jump n)) p ↔ models m (seed (jump m)) p := by
  apply transfer
  intro i j
  have casesAt : ∀ k, (pad n (fun _ => 0) k = 0 ∧ pad m (fun _ => 0) k = 0) ∨
      (pad n (fun _ => 0) k = n ∧ pad m (fun _ => 0) k = m) := by
    intro k
    match k with
    | 0 => exact .inl ⟨rfl,rfl⟩
    | 1 => exact .inr ⟨rfl,rfl⟩
    | _+2 => exact .inl ⟨rfl,rfl⟩
  have a := casesAt i
  have b := casesAt j
  unfold Near
  omega

def below (n : Nat) (s t : Data) :=
  (∀ x y, x ≤ n → y ≤ n → s.et x y → t.et x y) ∧
  (∀ x y, x ≤ n → y ≤ n → s.ef x y → t.ef x y) ∧
  (∀ x, x ≤ n → s.pt x → t.pt x) ∧ (∀ x, x ≤ n → s.pf x → t.pf x) ∧
  (∀ x, x ≤ n → s.qt x → t.qt x) ∧ (∀ x, x ≤ n → s.qf x → t.qf x)

theorem reflBelow (n : Nat) (s : Data) : below n s s := by
  simp [below]

def LeastAbove (p : Form) (n : Nat) (s r : Data) :=
  below n s r ∧ models n r p ∧
    ∀ t, below n s t → models n t p → below n r t

theorem oddEq (m : Nat) : result (2*m+1) (jump (2*m+1)) = seed (jump (2*m+1)) := by
  have h : live (2*m+1) (jump (2*m+1)) = fun _ => False :=
    funext (fun x => propext (iff_false_intro (oddDead m x)))
  simp [result,seed,output,inferQ,defineP,initial,h]

-- A contradiction already on seeds with every rail empty except E-true.
theorem noFlatFO :
    ¬ ∃ p : Form, ∀ n E, LeastAbove p n (seed E) (result n E) := by
  rintro ⟨p,h⟩
  let m := width p
  have odd := (h (2*m+1) (jump (2*m+1))).2.1
  rw [oddEq] at odd
  have even := (agree p (2*m) (2*m+1) (by dsimp [m]; omega)
    (by dsimp [m]; omega)).mpr odd
  have small := (h (2*m) (jump (2*m))).2.2 _ (reflBelow _ _) even
  exact small.2.2.2.1 0 (Nat.zero_le _) (.inr (evenLive m))

def pack : List Form → Form
  | [] => .eq 0 0
  | p::ps => .both p (pack ps)

theorem pack_models (n : Nat) (s : Data) (ps : List Form) :
    models n s (pack ps) ↔ ∀ p ∈ ps, models n s p := by
  induction ps with
  | nil => simp [models,pack,sat]
  | cons p ps ih =>
    change (models n s p ∧ models n s (pack ps)) ↔ _
    rw [ih]
    simp

theorem noFiniteTheory :
    ¬ ∃ ps : List Form, ∀ n E,
        (∀ p ∈ ps, models n (result n E) p) ∧
        ∀ t, below n (seed E) t → (∀ p ∈ ps, models n t p) →
            below n (result n E) t := by
  rintro ⟨ps,h⟩
  apply noFlatFO
  refine ⟨pack ps,?_⟩
  intro n E
  refine ⟨?_,(pack_models ..).mpr (h n E).1,?_⟩
  · simp [below,seed,result,initial]
  · exact fun t ht e => (h n E).2 t ht ((pack_models ..).mp e)

-- Characterize all terminal endpoints of false updates on the chosen seeds.
def EndFalse (n : Nat) (E : Rel) (s : Pred) :=
  trial n E s ∧ ∀ u : Pred, (∀ x, u x → ¬ s x) →
    (∀ x, u x → x ≤ n ∧ falseBody n E (fun y => s y ∨ u y) x) →
    ∀ x, ¬ u x

theorem end_iff (n : Nat) (E : Rel) (s : Pred) :
    EndFalse n E s ↔ s = live n E := by
  constructor
  · intro h
    funext x
    apply propext
    constructor
    · exact fun hs => ⟨s,h.1,hs⟩
    · intro hx
      apply Classical.byContradiction; intro miss
      let u := fun i => live n E i ∧ ¬ s i
      have ok : ∀ i, u i → i ≤ n ∧ falseBody n E (fun j => s j ∨ u j) i := by
        intro i hi
        obtain ⟨b,j,hj,e,lj⟩ := greatestTrial n E i hi.1
        refine ⟨b,j,hj,e,?_⟩
        by_cases yes : s j
        · exact .inl yes
        · exact .inr ⟨lj,yes⟩
      exact h.2 u (fun _ hi => hi.2) ok x ⟨hx,miss⟩
  · rintro rfl
    exact ⟨greatestTrial n E,terminal n E⟩

-- No formula list simultaneously represents even one terminal choice per input.
def readout (E : Rel) (s : Pred) : Data := { seed E with pf := s, qt := s }

theorem noTerminalRepresentation :
    ¬ ∃ ps : List Form, ∀ n E, ∃ s,
      EndFalse n E s ∧
      (∀ p ∈ ps, models n (readout E s) p) ∧
      ∀ t, below n (seed E) t → (∀ p ∈ ps, models n t p) →
          below n (readout E s) t := by
  rintro ⟨ps,h⟩
  apply noFiniteTheory
  refine ⟨ps,?_⟩
  intro n E
  obtain ⟨s,hs,hrest⟩ := h n E
  have eq : result n E = readout E s := by
    rw [(end_iff n E s).mp hs]
    simp [readout,result,seed,initial,output,inferQ,defineP]
  rw [eq]
  exact hrest

-- A separate obstruction for tests of whether the input itself is unchanged.
theorem noUnchangedTest :
    ¬ ∃ p : Form, ∀ n E, models n (seed E) p ↔ below n (result n E) (seed E) := by
  rintro ⟨p,h⟩
  let m := width p
  have odd := (h (2*m+1) (jump (2*m+1))).mpr (by rw [oddEq]; exact reflBelow _ _)
  have even := (agree p (2*m) (2*m+1) (by dsimp [m]; omega)
    (by dsimp [m]; omega)).mpr odd
  have bad := (h (2*m) (jump (2*m))).mp even
  exact bad.2.2.2.1 0 (Nat.zero_le _) (.inr (evenLive m))

-- Signed semantics for the operations used in this body.
structure Signs where
  yes : Prop
  no : Prop

def negSign (p : Signs) : Signs := ⟨p.no, p.yes⟩
def disjSign (p q : Signs) : Signs := ⟨p.yes ∨ q.yes, p.no ∧ q.no⟩
def allSign (n : Nat) (p : Nat → Signs) : Signs :=
  ⟨∀ y, y ≤ n → (p y).yes, ∃ y, y ≤ n ∧ (p y).no⟩

def body (n : Nat) (A B : Rel) (T F : Pred) (x : Nat) : Signs :=
  allSign n (fun y => disjSign (negSign ⟨A x y, B x y⟩) ⟨T y, F y⟩)

theorem bodySigns (n : Nat) (A B : Rel) (T F : Pred) (x : Nat) :
    ((body n A B T F x).yes ↔ ∀ y, y ≤ n → B x y ∨ T y) ∧
    ((body n A B T F x).no ↔ falseBody n A F x) := ⟨Iff.rfl,Iff.rfl⟩

def onSeed (n : Nat) (A : Rel) (T F : Pred) (x : Nat) :=
  body n A (seed A).ef T F x

theorem seedTrue (n : Nat) (A : Rel) (T F : Pred) (x : Nat) :
    (onSeed n A T F x).yes ↔ trueBody n T x := by
  simp [onSeed,body,allSign,disjSign,negSign,seed,trueBody]

-- Reset, simultaneous batches and terminality. Truth reads the old state,
-- falsity the proposed new one. Only the positive edge sign is populated.
def available (n : Nat) (T F U : Pred) : Prop :=
  ∀ x, U x → x ≤ n ∧ ¬ T x ∧ ¬ F x

inductive History (n : Nat) (E : Rel) : Pred → Pred → Prop
  | reset : History n E (fun _ => False) (fun _ => False)
  | markT {T F U : Pred} : History n E T F → available n T F U →
      (∀ x, U x → (onSeed n E T F x).yes) → History n E (fun x => T x ∨ U x) F
  | markF {T F U : Pred} : History n E T F → available n T F U →
      (∀ x, U x → (onSeed n E T (fun y => F y ∨ U y) x).no) →
      History n E T (fun x => F x ∨ U x)

def Stopped (n : Nat) (E : Rel) (T F : Pred) : Prop :=
  History n E T F ∧ ∀ U, available n T F U →
    ((∀ x, U x → (onSeed n E T F x).yes) ∨
     (∀ x, U x → (onSeed n E T (fun y => F y ∨ U y) x).no)) →
    ∀ x, ¬ U x

theorem invariant {n E T F} (h : History n E T F) :
    (∀ x, ¬ T x) ∧ trial n E F := by
  induction h with
  | reset => exact ⟨fun _ a => a, fun _ a => False.elim a⟩
  | markT _ _ ok ih =>
    refine ⟨?_, ih.2⟩
    rintro x (old|added)
    · exact ih.1 x old
    · have allT := (seedTrue ..).mp (ok x added)
      exact ih.1 0 (allT 0 (Nat.zero_le n))
  | markF _ fresh ok ih =>
    refine ⟨ih.1, ?_⟩
    rintro x (old|added)
    · obtain ⟨b,y,c,e,f⟩ := ih.2 x old
      exact ⟨b,y,c,e,.inl f⟩
    · exact ⟨(fresh x added).1, ok x added⟩

theorem stopped_iff (n : Nat) (E : Rel) (T F : Pred) :
    Stopped n E T F ↔ T = (fun _ => False) ∧ F = live n E := by
  constructor
  · intro h
    obtain ⟨nt,good⟩ := invariant h.1
    refine ⟨funext (fun i => propext (iff_false_intro (nt i))),
      (end_iff n E F).mp ⟨good, ?_⟩⟩
    intro U hu ok
    exact h.2 U (fun x a => ⟨(ok x a).1,nt x,hu x a⟩)
      (.inr (fun x a => (ok x a).2))
  · rintro ⟨rfl,rfl⟩
    constructor
    · have h : History n E (fun _ => False) (fun x => False ∨ live n E x) := by
        apply History.markF (U := live n E) History.reset
        · exact fun x a => ⟨(greatestTrial n E x a).1,id,id⟩
        · intro x a
          obtain ⟨_,y,b,e,c⟩ := greatestTrial n E x a
          exact ⟨y,b,e,.inr c⟩
      simpa using h
    · rintro U fr (yes|no)
      · exact fun x a => noTrue n x ((seedTrue ..).mp (yes x a))
      · exact terminal n E U (fun x a => (fr x a).2.2)
          (fun x a => ⟨(fr x a).1,no x a⟩)

-- Join the recomputed signs and evaluate the actual negated INF trigger.
def finish (E : Rel) (T F : Pred) : Data :=
  let s := seed E
  let pt := fun x => s.pt x ∨ T x
  let pf := fun x => s.pf x ∨ F x
  {s with pt := pt, pf := pf, qt := fun x => s.qt x ∨ (negSign ⟨pt x,pf x⟩).yes}

theorem finish_eq {n E T F} (h : Stopped n E T F) :
    finish E T F = readout E F := by
  obtain ⟨rfl,rfl⟩ := (stopped_iff n E T F).mp h
  simp [finish,negSign,readout,seed,initial]

theorem noHistoryRepresentation :
    ¬ ∃ ps : List Form, ∀ n E, ∃ T F,
      Stopped n E T F ∧
      (∀ p ∈ ps, models n (finish E T F) p) ∧
      ∀ t, below n (seed E) t → (∀ p ∈ ps, models n t p) →
          below n (finish E T F) t := by
  rintro ⟨ps,h⟩
  apply noTerminalRepresentation
  refine ⟨ps,?_⟩
  intro n E
  obtain ⟨T,F,done,rest⟩ := h n E
  rw [finish_eq done] at rest
  exact ⟨F,(end_iff n E F).mpr ((stopped_iff n E T F).mp done).2,rest⟩

-- Material rules: quantify a tuple in the object language, with arbitrary
-- formulas as conclusions (in particular all atomic conclusions).
structure Rule where
  binders : Nat
  guard : Form
  head : Form

def universally : Nat → Form → Form
  | 0, p => p
  | k+1, p => .neg (.ex (.neg (universally k p)))

def instances (n : Nat) (f : Env) : Nat → (Env → Prop) → Prop
  | 0, test => test f
  | k+1, test => ∀ x, x ≤ n → instances n (put f x) k test

theorem universally_sat (n : Nat) (s : Data) (f : Env) (k : Nat) (p : Form) :
    sat n s f (universally k p) ↔ instances n f k (fun g => sat n s g p) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [universally, sat, instances, not_exists, not_and, Classical.not_not, ih]

def sentence (r : Rule) :=
  universally r.binders (.neg (.both r.guard (.neg r.head)))

def respects (n : Nat) (s : Data) (r : Rule) :=
  instances n (fun _ => 0) r.binders (fun g => sat n s g r.guard → sat n s g r.head)

theorem rule_sat (n : Nat) (s : Data) (r : Rule) :
    models n s (sentence r) ↔ respects n s r := by
  unfold models sentence respects
  rw [universally_sat]
  simp only [sat, not_and, Classical.not_not]

theorem rules_sat (n : Nat) (s : Data) (rs : List Rule) :
    (∀ p ∈ rs.map sentence, models n s p) ↔ ∀ r ∈ rs, respects n s r := by
  simp [rule_sat]

-- Direct least-model equality, with the inclusion of the seed explicit.
def Represents (rs : List Rule) (n : Nat) (input final : Data) :=
  below n input final ∧ (∀ r ∈ rs, respects n final r) ∧
    ∀ t, below n input t → (∀ r ∈ rs, respects n t r) → below n final t

theorem noRuleRepresentation :
    ¬ ∃ rs : List Rule, ∀ n E, ∃ T F,
      Stopped n E T F ∧ Represents rs n (seed E) (finish E T F) := by
  rintro ⟨rs, cover⟩
  apply noHistoryRepresentation
  refine ⟨rs.map sentence, ?_⟩
  intro n E
  obtain ⟨T,F,h,_,ok,least⟩ := cover n E
  exact ⟨T,F,h,(rules_sat ..).mpr ok,
    fun t ext ht => least t ext ((rules_sat ..).mp ht)⟩

-- An explicit pair of counterexample candidates for each proposed compiler.
def worksAt (rs : List Rule) (n : Nat) : Prop :=
  ∃ T F, Stopped n (jump n) T F ∧
    Represents rs n (seed (jump n)) (finish (jump n) T F)

theorem stoppedResult {n E T F} (h : Stopped n E T F) :
    finish E T F = result n E := by
  rw [finish_eq h, ((stopped_iff n E T F).mp h).2]
  simp [readout,result,seed,output,initial,inferQ,defineP]

theorem fixedSeedTest {rs : List Rule} {n : Nat} (h : worksAt rs n) :
    models n (seed (jump n)) (pack (rs.map sentence)) ↔
      below n (result n (jump n)) (seed (jump n)) := by
  obtain ⟨T,F,stop,rep⟩ := h
  rw [stoppedResult stop] at rep
  rw [pack_models, rules_sat]
  constructor
  · exact fun satSeed => rep.2.2 _ (reflBelow _ _) satSeed
  · intro sub
    have he : live n (jump n) = fun _ => False := by
      funext x
      apply propext
      refine iff_false_intro (fun hx => ?_)
      exact sub.2.2.2.1 x ((greatestTrial n (jump n) x hx).1) (.inr hx)
    have same : result n (jump n) = seed (jump n) := by
      simp [result,seed,output,inferQ,defineP,initial,he]
    rw [same] at rep
    exact rep.2.1

theorem witnessPair (rs : List Rule) :
    let w := width (pack (rs.map sentence))
    ¬ worksAt rs (2*w) ∨ ¬ worksAt rs (2*w+1) := by
  let p := pack (rs.map sentence)
  let w := width p
  change ¬ worksAt rs (2*w) ∨ ¬ worksAt rs (2*w+1)
  by_cases ok : worksAt rs (2*w)
  · right
    intro odd
    have a := (fixedSeedTest odd).mpr (by rw [oddEq]; exact reflBelow _ _)
    have b := (agree p (2*w) (2*w+1) (by unfold w; omega) (by unfold w; omega)).mpr a
    have c := (fixedSeedTest ok).mp b
    exact c.2.2.2.1 0 (Nat.zero_le _) (.inr (evenLive w))
  · exact .inl ok

-- The syntactic threshold is exactly three times two to the quantifier rank.
def qr : Form → Nat
  | .ex a => qr a + 1
  | .neg a => qr a
  | .both a b => max (qr a) (qr b)
  | _ => 0

theorem rankWidth (p : Form) : width p = 3 * 2 ^ qr p := by
  induction p with
  | ex a ih => simp only [width,qr,ih,Nat.pow_succ,Nat.mul_two,Nat.mul_add]
  | neg a ih => exact ih
  | both a b ia ib =>
    simp only [width,qr,ia,ib]
    rcases Nat.le_total (qr a) (qr b) with h|h
    · rw [Nat.max_eq_right h, Nat.max_eq_right (Nat.mul_le_mul_left 3
        (Nat.pow_le_pow_right (by decide : 0 < 2) h))]
    · rw [Nat.max_eq_left h, Nat.max_eq_left (Nat.mul_le_mul_left 3
        (Nat.pow_le_pow_right (by decide : 0 < 2) h))]
  | _ => rfl

-- On an odd endpoint a single successful seed test suffices: no least
-- model needs to be computed, since the stopped output IS the seed.
theorem oddCriterion (rs : List Rule) (m : Nat) :
    worksAt rs (2*m+1) ↔ models (2*m+1) (seed (jump (2*m+1))) (pack (rs.map sentence)) := by
  constructor
  · intro h
    exact (fixedSeedTest h).mpr (by rw [oddEq]; exact reflBelow _ _)
  · intro h
    let n := 2*m+1
    have st := (stopped_iff n (jump n) (fun _ => False) (live n (jump n))).mpr ⟨rfl,rfl⟩
    refine ⟨_,_,st,?_⟩
    rw [stoppedResult st,oddEq]
    exact ⟨reflBelow _ _,(rules_sat ..).mp ((pack_models ..).mp h),fun _ hsub _ => hsub⟩

-- The parity of failure is chosen once for the entire tail, not per pair.
theorem failureTail (rs : List Rule) :
    let w := width (pack (rs.map sentence))
    (∀ m, w ≤ 2*m → ¬ worksAt rs (2*m)) ∨
    (∀ m, w ≤ 2*m+1 → ¬ worksAt rs (2*m+1)) := by
  let p := pack (rs.map sentence)
  let w := width p
  by_cases h : models w (seed (jump w)) p
  · left
    intro m large ok
    have a := (agree p w (2*m) (Nat.le_refl _) large).mp h
    have b := (fixedSeedTest ok).mp a
    exact b.2.2.2.1 0 (Nat.zero_le _) (.inr (evenLive m))
  · right
    intro m large ok
    exact h ((agree p w (2*m+1) (Nat.le_refl _) large).mpr ((oddCriterion rs m).mp ok))

-- On a single fixed domain move the target of the reset edge.
def anchored (n c : Nat) : Rel := fun x y => y = x + 2 ∨ (x = n ∧ y = c)

theorem cycleAt {n c : Nat} (hc : c ≤ n) (he : n%2 = c%2) :
    live n (anchored n c) c := by
  refine ⟨fun x => c ≤ x ∧ x ≤ n ∧ x%2 = c%2, ?_, by dsimp; omega⟩
  rintro x ⟨l,r,p⟩
  refine ⟨r,?_⟩
  by_cases t : x = n
  · exact ⟨c,hc,.inr ⟨t,rfl⟩,by omega,hc,rfl⟩
  · exact ⟨x+2,by omega,.inl rfl,by omega,by omega,by omega⟩

theorem escapeAt {n c : Nat} (he : n%2 ≠ c%2) (x : Nat) :
    ¬ live n (anchored n c) x := by
  rintro ⟨F,h,hx⟩
  let weight := fun i : Nat => (if i%2 = n%2 then n+1 else 0) + (n-i)
  suffices ∀ k i, weight i ≤ k → ¬ F i from this _ x (Nat.le_refl _) hx
  intro k
  induction k with
  | zero =>
    intro i hi fi
    obtain ⟨_,j,hj,e,_⟩ := h i fi
    unfold anchored at e
    dsimp [weight] at hi
    split at hi <;> omega
  | succ k ih =>
    intro i hi fi
    obtain ⟨_,j,hj,e,fj⟩ := h i fi
    apply ih j _ fj
    unfold anchored at e
    dsimp [weight] at hi ⊢
    split at hi <;> split <;> omega

def pin (n c : Nat) (f : Env) := pad n (put f c)

theorem pinStep {n c b d : Nat} {f g : Env}
    (h : Align (d+d) (pin n c f) (pin n b g)) (pos : 0 < d)
    (x : Nat) (hx : x ≤ n) :
    ∃ y, y ≤ n ∧ Align d (pin n c (put f x)) (pin n b (put g y)) := by
  obtain ⟨y,hy,w⟩ := addPoint (n:=n) (m:=n) (f:=put f c) (g:=put g b) h pos x hx
  let swap : Nat → Nat := fun i => if i = 2 then 3 else if i = 3 then 2 else i
  have rep (a u : Nat) (v : Env) (i : Nat) :
      pin n a (put v u) i = pad n (put (put v a) u) (swap i) := by
    match i with
    | 0 | 1 | 2 | 3 => rfl
    | j+4 =>
      have e : swap (j+4) = j+4 := by dsimp [swap]
      rw [e]; rfl
  refine ⟨y,hy,?_⟩
  intro i j
  rw [rep,rep,rep,rep]
  exact w _ _

theorem pinTransfer (p : Form) {n c b : Nat} {f g : Env}
    (h : Align (width p) (pin n c f) (pin n b g)) :
    sat n (seed (anchored n c)) f p ↔ sat n (seed (anchored n b)) g p := by
  induction p generalizing c b f g with
  | eq i j =>
    have a := h (i+3) (j+3)
    simp only [width,pin,pad,put,Near] at a
    simp only [sat]
    omega
  | et i j =>
    have a := h (i+3) (j+3)
    have u := h (i+3) 1
    have v := h (j+3) 2
    simp only [width,pin,pad,put,Near] at a u v
    simp only [sat,seed,anchored]
    omega
  | ef | pt | pf | qt | qf => exact Iff.rfl
  | neg p ih => exact not_congr (ih h)
  | both p t ip it =>
    exact and_congr (ip (fun i j => shrink (Nat.le_max_left _ _) (h i j)))
      (it (fun i j => shrink (Nat.le_max_right _ _) (h i j)))
  | ex p ih =>
    simp only [sat]
    constructor
    · rintro ⟨x,hx,e⟩
      obtain ⟨y,hy,u⟩ := pinStep (d:=width p) h (width_pos p) x hx
      exact ⟨y,hy,(ih u).mp e⟩
    · rintro ⟨y,hy,e⟩
      obtain ⟨x,hx,u⟩ := pinStep (d:=width p) (flipped h) (width_pos p) y hy
      exact ⟨x,hx,(ih u).mp e⟩

theorem pinAgree (p : Form) (n c b : Nat)
    (l : width p ≤ c) (r : c + width p ≤ n)
    (l' : width p ≤ b) (r' : b + width p ≤ n) :
    models n (seed (anchored n c)) p ↔ models n (seed (anchored n b)) p := by
  apply pinTransfer
  have vals (i : Nat) :
      let u := pin n c (fun _ => 0) i
      let v := pin n b (fun _ => 0) i
      (u=0 ∧ v=0) ∨ (u=n ∧ v=n) ∨ (u=c ∧ v=b) := by
    match i with
    | 0 => exact .inl ⟨rfl,rfl⟩
    | 1 => exact .inr (.inl ⟨rfl,rfl⟩)
    | 2 => exact .inr (.inr ⟨rfl,rfl⟩)
    | _+3 => exact .inl ⟨rfl,rfl⟩
  intro i j
  have a := vals i
  have t := vals j
  dsimp only at a t
  unfold Near
  omega

-- The compiler can now depend on the cardinality. Only its rank is charged.
def coversSize (rs : List Rule) (n : Nat) :=
  ∀ E : Rel, ∃ T F, Stopped n E T F ∧ Represents rs n (seed E) (finish E T F)

-- First separate the fixed-size FO obstruction from the translation of rules.
theorem formulaSizeBound (p : Form) (n : Nat)
    (ok : ∀ E : Rel, LeastAbove p n (seed E) (result n E)) :
    n ≤ 2 * width p := by
  let w := width p
  change n ≤ 2*w
  apply Nat.le_of_not_gt
  intro large
  obtain ⟨c,b,hc,hb,ec,eb⟩ : ∃ c b : Nat, (w ≤ c ∧ c ≤ w+1) ∧
      (w ≤ b ∧ b ≤ w+1) ∧ n%2 = c%2 ∧ n%2 ≠ b%2 := by
    by_cases h : n%2 = w%2
    · exact ⟨w,w+1,by omega,by omega,h,by omega⟩
    · exact ⟨w+1,w,by omega,by omega,by omega,h⟩
  have cmp := pinAgree p n c b hc.1 (by change c+w ≤ n; omega) hb.1
    (by change b+w ≤ n; omega)
  have pathModel := (ok (anchored n b)).2.1
  have dead : live n (anchored n b) = fun _ => False :=
    funext (fun x => propext (iff_false_intro (escapeAt eb x)))
  have unchanged : result n (anchored n b) = seed (anchored n b) := by
    simp [result, output, defineP, inferQ, initial, seed, dead]
  rw [unchanged] at pathModel
  have bound := (ok (anchored n c)).2.2 _ (reflBelow _ _) (cmp.mpr pathModel)
  exact bound.2.2.2.1 c (by omega) (.inr (cycleAt (by omega) ec))

theorem sizeBound (rs : List Rule) (n : Nat) (ok : coversSize rs n) :
    n ≤ 2 * width (pack (rs.map sentence)) := by
  apply formulaSizeBound
  intro E
  obtain ⟨T,F,stop,rep⟩ := ok E
  rw [stoppedResult stop] at rep
  refine ⟨rep.1, (pack_models ..).mpr ((rules_sat ..).mpr rep.2.1), ?_⟩
  intro t ext h
  exact rep.2.2 t ext ((rules_sat ..).mp ((pack_models ..).mp h))

theorem rankLower (rs : List Rule) (n : Nat) (ok : coversSize rs n) :
    n ≤ 6 * 2 ^ qr (pack (rs.map sentence)) := by
  have h := sizeBound rs n ok
  rw [rankWidth] at h
  omega

#print Stopped
#print Represents
#print coversSize
#print LeastAbove
#check formulaSizeBound
#print axioms formulaSizeBound
#check rankLower
#print axioms cycleAt
#print axioms escapeAt
#print axioms pinStep
#print axioms pinTransfer
#print axioms pinAgree
#print axioms sizeBound
#print axioms rankLower
#check failureTail
#print axioms rankWidth
#print axioms oddCriterion
#print axioms failureTail
#check witnessPair
#print axioms stoppedResult
#print axioms fixedSeedTest
#print axioms witnessPair
#check Represents
#check noRuleRepresentation
#print axioms universally_sat
#print axioms rule_sat
#print axioms rules_sat
#print axioms noRuleRepresentation
#check noUnchangedTest
#check stopped_iff
#check noHistoryRepresentation
#print axioms bodySigns
#print axioms seedTrue
#print axioms finish_eq
#print axioms noUnchangedTest
#print axioms greatestTrial
#print axioms noTrue
#print axioms terminal
#print axioms closure
#print axioms evenLive
#print axioms oddDead
#print axioms evenChanges
#print axioms oddFixed
#print axioms extend
#print axioms transfer
#print axioms agree
#print axioms noFlatFO
#print axioms noFiniteTheory
#print axioms end_iff
#print axioms noTerminalRepresentation
#print axioms invariant
#print axioms stopped_iff
#print axioms noHistoryRepresentation
end Propagation
