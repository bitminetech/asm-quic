import Expected.QuicDropSpaceRecordsContract
import Expected.QuicSetLossTimerRFCPath

namespace Quic.DropSpaceRecords

set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Registered
open Quic.Baseline (Region Address)
open Quic.Put24.Contract (Load Profile)
open Quic.SetLossTimer.RFC9002 (First)

def Fits (r : Region) (x : Address) (n : Nat) : Prop :=
  r.base.toNat ≤ x.toNat ∧ x.toNat+n ≤ r.base.toNat+r.size

structure Buffers where
  base : Address
  state : Address
  extent : Nat
  request : Address
  sp : Address
  ret : Address
  deriving DecidableEq

def offset (a : Address) (i : Nat) := a + BitVec.ofNat 64 i

def Buffers.ram (b : Buffers) : Region := ⟨b.state,b.extent⟩
def Buffers.input (b : Buffers) : Region := ⟨b.request,16⟩
def Buffers.stack (b : Buffers) (p : Profile) : Region :=
  ⟨b.sp-BitVec.ofNat 64 (stackLimit p-p.stack),stackLimit p⟩
def Buffers.frame (b : Buffers) (p : Profile) : Region :=
  ⟨(b.stack p).base,stackLimit p-p.stack⟩

def view (f : (Address → BitVec 8)) (r : Region) : Bytes := fun i => UInt8.ofBitVec (f (offset r.base i))
def Mirrors (f : (Address → BitVec 8)) (r : Region) (d : Bytes) : Prop :=
  ∀ i < r.size, view f r i = d i

structure Public where
  b : Buffers
  q : Request
  r : Ring
  bytesInFlight : Nat
  record : Nat → PublicRecord

def logical (r : Ring) (j : Nat) := if j < r.head then j+r.capacity-r.head else j-r.head
def active (k : Public) (j : Nat) :=
  let row := k.record (logical k.r j)
  row.live && !(row.space == k.q.space)

structure Input where
  b : Buffers
  data : Bytes
  raw : Bytes
  q : Request
  r : Ring

def Input.key (a : Input) : Public :=
  ⟨a.b,a.q,a.r,readWord a.data (flight a.q),fun i =>
    if i < a.r.count then publicRecord (readWord a.data (a.r.infoOffset i)) else ⟨false,0,false,0⟩⟩

def conn (b : Buffers) (q : Request) := offset b.state q.connection
def position (r : Ring) (i : Nat) := r.records + 128 * r.slot i
variable {E : Type}

structure Schedule (E : Type) where
  setup : Public → List E
  round : Public → Nat → List E
  finish : Public → List E

def Schedule.rounds (z : Schedule E) (k : Public) : Nat → List E
  | 0 => z.setup k
  | n+1 => z.rounds k n ++ z.round k n

def Schedule.events (z : Schedule E) (k : Public) := z.rounds k k.r.count ++ z.finish k

structure Loan where
  readable : Address → Prop
  exclusive : Address → Prop
  ordinary : Address → Prop
  executable : Address → Prop
  concurrent : List (Region × Bool)

def imageAt (p : Profile) (b : Buffers) (image : Linked.Image) :=
  b.base - BitVec.ofNat 64 ((Linked.retirement p).entry - image.entry)

def blocks (p : Profile) (b : Buffers) : List (Address × List UInt8) :=
  ((Linked.images p).map fun x => (imageAt p b x,x.bytes ++ x.fetchSuffix)) ++
  ((Linked.incoming p).map fun e =>
    let setup := e.setup.flatMap Prod.snd
    (b.base + BitVec.ofNat 64 e.site - BitVec.ofNat 64 (Linked.retirement p).entry -
      BitVec.ofNat 64 setup.length,setup ++ e.encoding ++ e.continuation))

structure Loaded (p : Profile) (b : Buffers) (load : Load p) (read : Address → BitVec 8) (loan : Loan) : Prop where
  base : b.base = load.actualEntry
  ret : b.ret = offset load.actualCall p.callLength
  linked : load.linkedEntry = BitVec.ofNat 64 (Linked.retirement p).entry
  selected : ∃ e ∈ Linked.incoming p, load.linkedCall = BitVec.ofNat 64 e.site
  children : ∀ x ∈ Linked.images p,
    (imageAt p b x).toNat = (x.entry : Int) + load.slide.toInt
  mapping : ∀ block ∈ blocks p b,
    let region := Region.mk block.1 block.2.length
    region.Valid ∧ region.Disjoint b.ram ∧ region.Disjoint b.input ∧ region.Disjoint (b.stack p) ∧
    ∀ j (hj : j < block.2.length), read (offset block.1 j) = block.2[j].toBitVec ∧
      loan.executable (offset block.1 j)
  outside : ∀ x ∈ Linked.images p,
    ¬ (Region.mk (imageAt p b x) (x.bytes.length + x.fetchSuffix.length)).Contains b.ret

structure Valid (p : Profile) (a : Input) (l : Layout a.q a.r) (loan : Loan) : Prop where
  layout : ValidLayout a.q a.r l
  state : l.state = a.b.ram
  input : l.input = a.b.input
  stack : l.stack = a.b.stack p
  low : stackLimit p - p.stack ≤ a.b.sp.toNat
  request : decode a.raw = a.q
  ring : ring a.data a.q = a.r
  accounting : Accounting a.data a.q a.r
  reads : ∀ r ∈ [l.state,l.input,l.stack], ∀ x, r.Contains x → loan.readable x ∧ loan.ordinary x
  writes : ∀ r ∈ [l.state,a.b.frame p], ∀ x, r.Contains x → loan.exclusive x
  interference : ∀ pair ∈ loan.concurrent, pair.1.Disjoint l.state ∧ pair.1.Disjoint l.stack ∧
    (pair.2 = true → pair.1.Disjoint l.input)

structure Model (p : Profile) where
  callees : Prop
  Call : Type
  State : Type
  Event : Type
  input : Call → Input
  initial : Call → State
  step : Call → State → Option State
  stop : Call → State → Prop
  execution : Call → State → List Event → Prop
  status : State → Option Address
  abi : Call → State → Prop
  frame : Call → State → Prop
  bytes : Call → State → Bytes
  plan : Public → List Event

variable {p : Profile} (m : Model p)

def Returned (a : m.Call) (t : m.State) := First (m.step a) (m.stop a) (m.initial a) t
def Correct (a : m.Call) (t : m.State) :=
  let data := m.input a
  m.status t = some 0 ∧ (run data.data data.raw).2 = 0 ∧
    ∀ i < data.b.extent, m.bytes a t i = (run data.data data.raw).1 i

structure Witness (a : m.Call) (t : m.State) (es : List m.Event) : Prop where
  first : Returned m a t
  execution : m.execution a t es
  trace : es = m.plan (m.input a).key
  steps : es.length ≤ stepLimit p (m.input a).r
  abi : m.abi a t
  frame : m.frame a t
  result : Correct m a t

def Total := ∀ a, ∃ t es, Witness m a t es
def Every := ∀ a t, Returned m a t → ∃ es, Witness m a t es
def Control := ∀ a b, (m.input a).key = (m.input b).key → ∀ t u x y,
    Witness m a t x → Witness m b u y → x = y
def Costs := ∀ a b, (m.input a).key = (m.input b).key → ∀ t u x y,
    Witness m a t x → Witness m b u y → ∀ cost : m.Event → Nat, (x.map cost).sum = (y.map cost).sum
def Results := ∀ a t, Returned m a t → Correct m a t
def Rollback := ∀ a t, Returned m a t → m.status t ≠ some 0 →
  ∀ i < (m.input a).b.extent, m.bytes a t i = (m.input a).data i
def Independent := ∀ a b, (m.input a).data = (m.input b).data → (m.input a).raw = (m.input b).raw →
  ∀ t u, Returned m a t → Returned m b u → m.status t = m.status u ∧
    ∀ i < min (m.input a).b.extent (m.input b).b.extent, m.bytes a t i = m.bytes b u i

def requirements : Quic.Baseline.Requirements where
  image := (Linked.retirement p).bytes
  referenceStatus := Results m
  sufficientCapacity := Results m
  referenceOutput := Results m ∧ ReferenceFrame
  priorContentsIndependent := Independent m
  rollback := Rollback m
  commitPropagation := Every m
  memoryBounds := Every m
  resourceOwnership := Every m
  lifetime := Every m
  noBorrowedPendingAccess := Every m
  cancellationSafety := Every m
  noDoubleRelease := Every m
  transferredObligations := Every m
  calleePreconditions := m.callees ∧ Every m
  callingConvention := Every m
  concurrency := Every m
  memoryOrdering := Every m
  terminationAndBounds := Total m ∧ Every m
  progressAssumptions := Total m
  confidentialityClassification := Control m
  publicControlAndAddresses := Control m
  callerConfidentialityObligations := Control m
  timingModel := Costs m
  permittedDisclosure := Results m ∧ Control m
  otherTimingClaims := Costs m
  interactionReference := Every m
  effectPaths := Every m
  queuedOwnership := Every m
  integrationClaims := Every m

end Registered

end Quic.DropSpaceRecords
