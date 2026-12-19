import Proofs.QuicTPRead

namespace Quic.TPRead

/-- The token is an opaque payload. The parser uses its length and presence. -/
def erase (p : Pending) : Pending :=
  {p with token := p.token.map (fun _ => [])}

/-- Change an opaque value without changing the public framing. -/
inductive SameValue (id : Nat) (x y : Wire) : Prop where
  | same (h : x = y)
  | opaqueBytes (kind : id = 2 ∨ id = 13 ∨ 16 < id) (size : x.length = y.length)

/-- Parsed fields have matching public boundaries. An unparseable trailing
    header may always be shared verbatim, including a truncated integer. -/
inductive Visible : Wire → Wire → Prop where
  | same (wire) : Visible wire wire
  | next {a b id v w xs ys}
      (left : field a = some (id,v,xs))
      (right : field b = some (id,w,ys))
      (size : a.length = b.length)
      (value : SameValue id v w)
      (rest : Visible xs ys) : Visible a b

theorem Visible.size {a b : Wire} (h : Visible a b) : a.length = b.length := by
  cases h with
  | same => rfl
  | next _ _ size _ _ => exact size

theorem erase_before (c : Context) (p : Pending) (id : Nat) (v : Wire) :
    (accept c p id v).map erase = (accept c (erase p) id v).map erase := by
  by_cases h : 16 < id
  · simp [accept,h,erase,Function.comp_def]
  by_cases known : id ∈ p.seen
  · simp [accept,h,guard,known,erase]
    rfl
  simp [accept,h,guard,known,erase]
  split <;> simp [erase,Function.comp_def] <;>
    (repeat' split <;> simp_all)
  congr 1
  funext x
  split <;> simp [erase,Function.comp_def]
theorem opaque_step (c : Context) {p q : Pending} {id : Nat} {x y : Wire}
    (start : erase p = erase q) (values : SameValue id x y) :
    (accept c p id x).map erase = (accept c q id y).map erase := by
  rw [erase_before c p, erase_before c q, start]
  cases values with
  | same eq => rw [eq]
  | opaqueBytes kind len =>
    rcases kind with rfl | rfl | unknown
    · simp [accept,guard,len,erase]
      repeat' split <;> simp_all [erase,Function.comp_def]
    · rfl
    · simp [accept,unknown]

/-- Reference control observations. The machine trace also needs instruction
    fetches, memory addresses and the traces of the checked callees. -/
inductive Decision where
  | finish (accepted : Bool)
  | truncated
  | parameter (id width remaining : Nat) (accepted : Bool)
  deriving DecidableEq

def decisions (c : Context) : Nat → Pending → Wire → List Decision
  | _, p, [] => [.finish (complete c p)]
  | 0, _, _ :: _ => [.truncated]
  | n + 1, p, b :: bs =>
    match field (b :: bs) with
    | none => [.truncated]
    | some (id, v, rest) =>
      match accept c p id v with
      | none => [.parameter id v.length rest.length false]
      | some q => .parameter id v.length rest.length true :: decisions c n q rest

theorem visible_step {a b : Wire} (h : Visible a b) :
    (field a = none ∧ field b = none) ∨
    ∃ id v w xs ys, field a = some (id,v,xs) ∧ field b = some (id,w,ys) ∧
      SameValue id v w ∧ Visible xs ys := by
  cases h with
  | next l r _ value rest => exact .inr ⟨_,_,_,_,_,l,r,value,rest⟩
  | same =>
    cases h : field a with
    | none => exact .inl ⟨rfl,rfl⟩
    | some z =>
      obtain ⟨id,v,xs⟩ := z
      exact .inr ⟨id,v,v,xs,xs,rfl,rfl,.same rfl,.same _⟩

theorem two_runs (c : Context) (fuel : Nat) {p q : Pending} {a b : Wire}
    (start : erase p = erase q) (inputs : Visible a b) :
    (parse c fuel p a).map erase = (parse c fuel q b).map erase ∧
    decisions c fuel p a = decisions c fuel q b := by
  have complete_eq : complete c p = complete c q := by
    have same := congrArg Pending.seen start
    simp only [erase] at same
    simp only [complete,same]
  have size := inputs.size
  induction fuel generalizing p q a b with
  | zero =>
    cases a <;> cases b <;> simp_all [parse,decisions]
  | succ n ih =>
    cases a <;> cases b <;> try simp at size
    case nil.nil =>
      simp only [parse,decisions,complete_eq]
      split <;> simp_all
    case cons.cons =>
      rcases visible_step inputs with ⟨l,r⟩ | ⟨id,v,w,xs,ys,l,r,value,rest⟩
      · simp [parse,decisions,l,r]
      have len : v.length = w.length := by
        cases value with
        | same eq => rw [eq]
        | opaqueBytes _ eq => exact eq
      have same := opaque_step c start value
      cases left : accept c p id v <;> cases right : accept c q id w <;>
        simp [left,right] at same
      · simp [parse,decisions,l,r,left,right,len,rest.size]
      · have recEq := ih same rest (by
          have seen := congrArg Pending.seen same
          simp only [erase] at seen
          simp only [complete,seen]) rest.size
        simp [parse,decisions,l,r,left,right,len,rest.size,recEq.1,recEq.2]

theorem status_and_decisions (c : Context) (before other : State) {a b : Wire}
    (h : Visible a b) :
    (reference c before a).1 = (reference c other b).1 ∧
    decisions c (a.length / 2) {} a = decisions c (b.length / 2) {} b := by
  have pair := two_runs c (b.length / 2) (p := {}) (q := {}) rfl h
  rw [h.size]
  refine ⟨?_,pair.2⟩
  have eq := pair.1
  unfold reference
  rw [h.size]
  cases x : parse c (b.length / 2) {} a <;> cases y : parse c (b.length / 2) {} b <;>
    simp [x,y] at eq ⊢

namespace Example

def context : Context := ⟨false,false,[],[],[]⟩
def initial : State := ⟨{},none,0⟩
def wire (b : UInt8) : Wire := [2,16] ++ List.replicate 16 b ++ [15,0,0,0]

/-- The disclosure relation permits different received tokens even when both
    parses succeed and install different secret bytes. -/
theorem different_tokens :
    Visible (wire 0) (wire 255) ∧
    reference context initial (wire 0) = (0,⟨{},some (List.replicate 16 0),0⟩) ∧
    reference context initial (wire 255) = (0,⟨{},some (List.replicate 16 255),0⟩) := by
  refine ⟨.next (id := 2) (v := List.replicate 16 0) (w := List.replicate 16 255)
    (xs := [15,0,0,0]) (ys := [15,0,0,0]) ?_ ?_ rfl
    (.opaqueBytes (.inl rfl) rfl) (.same _), ?_⟩
  · rfl
  · rfl
  · decide +kernel

end Example
end Quic.TPRead
