import Expected.QuicEqualCall

namespace Quic.Equal.Registered
open Quic.Baseline Quic.Put24.Contract

structure Public where
  entry : Address
  a : Address
  b : Address
  countPointer : Address
  output : Address
  stack : Address
  resume : Address
  count : Nat
  deriving DecidableEq

def region (base : Address) (bytes : Nat) : Region := ⟨base, bytes⟩

def InsideAccess (r : Region) (p : Address) (width : Nat) : Prop :=
  r.base.toNat ≤ p.toNat ∧ p.toNat + width ≤ r.base.toNat + r.size

def dataReads (p : Profile) (k : Public) : List Region :=
  [region k.a k.count, region k.b k.count, region k.countPointer 8, region k.stack p.stack]

def activeBytes (p : Profile) : Nat := textSize p + if p = .linuxRV then 2 else 0

def code (p : Profile) (k : Public) : Region := region k.entry (activeBytes p)

def resultRegion (k : Public) : Region := region k.output 8

/-- Borrowed regions are fixed for the complete invocation. Read loans may
overlap. The runtime enforces virtual and physical exclusivity for the write
loan against concurrent native code and other memory agents. -/
structure Leases (p : Profile) (k : Public) (other : List (Region × Bool)) : Prop where
  readsValid : ∀ r ∈ dataReads p k, r.Valid
  outputValid : (resultRegion k).Valid
  codeValid : (code p k).Valid
  resultSeparate : ∀ r ∈ code p k :: dataReads p k, (resultRegion k).Disjoint r
  concurrentInput : ∀ r ∈ code p k :: dataReads p k, ∀ loan ∈ other,
    AllowsConcurrent r loan.1 false loan.2
  concurrentOutput : ∀ loan ∈ other, AllowsConcurrent (resultRegion k) loan.1 true loan.2
  countAligned : k.countPointer.toNat % 8 = 0
  outputAligned : k.output.toNat % 8 = 0

structure Event where
  pc : Address
  fetch : Nat
  read : Option (Address × Nat)
  write : Option (Address × Nat)
  deriving DecidableEq

def SafeEvent (p : Profile) (k : Public) (event : Event) : Prop :=
  InsideAccess (code p k) event.pc event.fetch ∧
    (∀ a w, event.read = some (a,w) → ∃ r ∈ dataReads p k, InsideAccess r a w) ∧
    (∀ a w, event.write = some (a,w) → InsideAccess (resultRegion k) a w) ∧
    (event.pc - k.entry).toNat < textSize p

/-- Charge all machine fetches and data accesses at value-independent costs
under fixed public machine history. The platform deploys a matching timing
configuration, including DIT or an appropriate architectural guarantee. -/
def timing (cost : Event → Nat) (trace : List Event) : Nat := (trace.map cost).sum

structure Machine (p : Profile) where
  State : Type
  image : List UInt8
  admitted : Load p → State → Prop
  publicKey : Load p → State → Public
  bytes : State → ByteMemory
  interaction : List Event → List ExternalAction
  observed : Load p → State → List Event → State → Prop
  status : State → Address
  frame : Load p → State → State → Prop
  returned : Load p → State → State → Prop
  disclosure : Load p → State → State → Prop
  writtenWord : State → Address → Address
  leases : Load p → State → List (Region × Bool) → Prop
  bound : Nat → Nat

def Results {p} (m : Machine p) (P : Load p → m.State → List Event → m.State → Prop) : Prop :=
  ∀ load before trace after, m.admitted load before → m.observed load before trace after →
    P load before trace after

def Status {p} (m : Machine p) : Prop := Results m fun _ _ _ after => m.status after = 0

def Spec {p} (m : Machine p) : Prop := Results m fun load before _ after =>
  let k := m.publicKey load before
  m.writtenWord after k.output = (reference (m.bytes before) k.a k.b k.count).2

def Footprint {p} (m : Machine p) : Prop := Results m fun load before trace _ =>
  ∀ event ∈ trace, SafeEvent p (m.publicKey load before) event

def Retires {p} (m : Machine p) : Prop :=
  (∀ load before, m.admitted load before → ∃ trace after, m.observed load before trace after) ∧
  Results m fun load before trace _ => trace.length ≤ m.bound (m.publicKey load before).count

def Paired {p} (m : Machine p) (P : List Event → List Event → Prop) : Prop :=
  ∀ load before t after load' before' t' after',
    m.admitted load before → m.admitted load' before' →
    m.observed load before t after → m.observed load' before' t' after' →
    m.publicKey load before = m.publicKey load' before' → P t t'

def CoveredLeases {p} (m : Machine p) : Prop :=
  ∀ load before, m.admitted load before → ∃ external, m.leases load before external ∧
    Leases p (m.publicKey load before) external

def NoEffects {p} (m : Machine p) : Prop :=
  Results m fun _ _ trace _ => m.interaction trace = []

def requirements {p} (m : Machine p) : Requirements :=
  Quic.Put24.Contract.requirements {
    image := m.image
    loading := LoadPreserved p
    status := Status m
    capacity := Status m
    output := Spec m
    independence := Spec m
    rollback := Results m fun _ before _ after => m.status after ≠ 0 → m.bytes before = m.bytes after
    commits := Results m fun _ before _ after => m.status after ≠ 0 → m.bytes before = m.bytes after
    footprint := Footprint m ∧ CoveredLeases m
    abi := Results m fun load before _ after => m.frame load before after ∧ m.returned load before after
    execution := Retires m
    trace := Paired m Eq
    disclosure := Results m fun load before _ after => m.disclosure load before after
    timing := ∀ cost, Paired m (fun a b => timing cost a = timing cost b)
    interaction := NoEffects m }

end Quic.Equal.Registered
