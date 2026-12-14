import Expected.QuicEqualBaseline
import Reference.QuicCidIs

namespace Quic.CidIs.Registered

open Quic.Baseline
open Quic.Put24.Contract hiding Event
open Quic.Equal.Registered (Event InsideAccess region timing)

structure Public where
  entry : Address
  callee : Address
  p : Address
  n : Address
  q : Address
  m : Address
  output : Address
  stack : Address
  resume : Address
  count : Nat
  extent : Nat
  deriving DecidableEq

def Public.compares (k : Public) : Prop := k.count = k.extent ∧ k.count ≤ CidPut.wireLimit

instance (k : Public) : Decidable k.compares :=
  inferInstanceAs (Decidable (_ ∧ _))

def Public.readCount (k : Public) : Nat := if k.compares then k.count else 0

def Public.calleeKey (k : Public) : Quic.Equal.Registered.Public :=
  ⟨k.callee, k.p, k.q, k.n, k.output, k.stack, k.resume, k.count⟩

def textSize : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 52
  | .linuxRV => 48
  | _ => 35

def ownCode (p : Profile) (k : Public) : Region := region k.entry (textSize p)
def calleeCode (p : Profile) (k : Public) : Region := Quic.Equal.Registered.code p k.calleeKey
def output (k : Public) : Region := region k.output 8

def inputs (p : Profile) (k : Public) : List Region :=
  [region k.p k.readCount, region k.q k.readCount, region k.n 8, region k.m 32, region k.stack p.stack]

def borrowed (p : Profile) (k : Public) : List Region :=
  ownCode p k :: calleeCode p k :: inputs p k

structure Leases (p : Profile) (k : Public) (external : List (Region × Bool)) : Prop where
  valid : ∀ r ∈ borrowed p k, r.Valid
  outputValid : (output k).Valid
  outputSeparate : ∀ r ∈ borrowed p k, (output k).Disjoint r
  concurrentInputs : ∀ r ∈ borrowed p k, ∀ loan ∈ external, AllowsConcurrent r loan.1 false loan.2
  concurrentOutput : ∀ loan ∈ external, AllowsConcurrent (output k) loan.1 true loan.2
  separateCode : (ownCode p k).Disjoint (calleeCode p k)
  callerOutside : ¬ (ownCode p k).Contains k.resume ∧ ¬ (calleeCode p k).Contains k.resume
  spanAligned : k.p.toNat % 8 = 0
  countAligned : k.n.toNat % 8 = 0
  extentAligned : k.m.toNat % 8 = 0
  outputAligned : k.output.toNat % 8 = 0

def SafeEvent (p : Profile) (k : Public) (event : Event) : Prop :=
  0 < event.fetch ∧
    (InsideAccess (ownCode p k) event.pc event.fetch ∨ InsideAccess (calleeCode p k) event.pc event.fetch) ∧
    (∀ a w, event.read = some (a,w) → ∃ r ∈ inputs p k, InsideAccess r a w) ∧
    (∀ a w, event.write = some (a,w) → InsideAccess (output k) a w)

structure Machine (p : Profile) where
  State : Type
  image : List UInt8
  admitted : Load p → State → Prop
  publicKey : Load p → State → Public
  bytes : State → Quic.Equal.ByteMemory
  word : State → Address → Address
  status : State → Address
  frame : Load p → State → State → Prop
  abi : Load p → State → State → Prop
  disclosure : Load p → State → State → Prop
  transferred : Load p → State → List Event → State → Prop
  observed : Load p → State → List Event → State → Prop
  interactions : List Event → List ExternalAction
  bound : Nat → Nat

def Results {p} (m : Machine p) (P : Load p → m.State → List Event → m.State → Prop) : Prop :=
  ∀ load s trace t, m.admitted load s → m.observed load s trace t → P load s trace t

def Paired {p} (m : Machine p) (P : List Event → List Event → Prop) : Prop :=
  ∀ load s trace t load' s' trace' t', m.admitted load s → m.admitted load' s' →
    m.observed load s trace t → m.observed load' s' trace' t' →
    m.publicKey load s = m.publicKey load' s' → P trace trace'

def Result {p} (m : Machine p) : Prop :=
  Results m fun load s _ t =>
    let k := m.publicKey load s
    m.word t k.output = (reference (m.bytes s) k.p k.m k.count k.extent).2

def Safe {p} (m : Machine p) : Prop :=
  Results m fun load s trace _ => ∀ e ∈ trace, SafeEvent p (m.publicKey load s) e

def Held {p} (m : Machine p) : Prop :=
  ∀ load s, m.admitted load s → ∃ external, Leases p (m.publicKey load s) external

def Finite {p} (m : Machine p) : Prop :=
  (∀ load s, m.admitted load s → ∃ trace t, m.observed load s trace t) ∧
    Results m fun load s trace _ => trace.length ≤ m.bound (m.publicKey load s).count

def NoInteraction {p} (m : Machine p) : Prop := Results m fun _ _ trace _ => m.interactions trace = []

def requirements {p} (m : Machine p) : Requirements :=
  let r := Quic.Put24.Contract.requirements {
    image := m.image
    loading := LoadPreserved p
    status := Results m fun _ _ _ t => m.status t = 0
    capacity := Results m fun _ _ _ t => m.status t = 0
    output := Result m
    independence := Result m
    rollback := Results m fun _ s _ t => m.status t ≠ 0 → m.bytes s = m.bytes t
    commits := Results m fun _ s _ t => m.status t ≠ 0 → m.bytes s = m.bytes t
    footprint := Safe m ∧ Held m
    abi := Results m fun load s _ t => m.frame load s t ∧ m.abi load s t
    execution := Finite m
    trace := Paired m Eq
    disclosure := Results m fun load s _ t => m.disclosure load s t
    timing := ∀ cost, Paired m fun a b => timing cost a = timing cost b
    interaction := NoInteraction m }
  { r with calleePreconditions := Results m m.transferred ∧
      ∀ load s, m.admitted load s →
        let k := (m.publicKey load s).calleeKey
        k.a.toNat % 8 = 0 ∧ k.b.toNat % 8 = 0 }

end Quic.CidIs.Registered
