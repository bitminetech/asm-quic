import Expected.QuicStreamLostImages
import Expected.QuicSetLossTimerRFCPath
import Reference.QuicStreamLost

namespace Quic.StreamLoss.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.CrxTouches.Registered (Obs)
open Quic.RangesAdd (ByteMemory active wellFormed)
open Quic.RangesRemove (count)
open Quic.StreamLost (Request stateAt requestAt lostRange retryFin update insert)
open Quic.StreamLost.Linked
open Quic.SetLossTimer.RFC9002 (First)
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

def Offset (x : Address) (i : Nat) := x + BitVec.ofNat 64 i

structure Buffers where
  entry : Address
  target : Address
  state : Address
  request : Address
  sp : Address
  ret : Address
  deriving DecidableEq

def stackLimit : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 136
  | .linuxRV => 144
  | _ => 128

def frameSize (p : Profile) := stackLimit p - p.stack
def Buffers.ram (b : Buffers) : Region := ⟨b.state,352⟩
def Buffers.input (b : Buffers) : Region := ⟨b.request,24⟩
def Buffers.stack (b : Buffers) (p : Profile) : Region :=
  ⟨b.sp - BitVec.ofNat 64 (frameSize p),stackLimit p⟩
def Buffers.frame (b : Buffers) (p : Profile) : Region :=
  ⟨(b.stack p).base,frameSize p⟩
def Buffers.code (b : Buffers) (p : Profile) : Region := ⟨b.entry,(text p).length⟩
def calleeSize : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 298
  | .linuxRV => 248
  | _ => 368
def Buffers.callee (b : Buffers) (p : Profile) : Region := ⟨b.target,calleeSize p⟩
def Buffers.entryText (b : Buffers) (p : Profile) (e : Incoming) : Region :=
  ⟨b.ret - BitVec.ofNat 64 p.callLength - BitVec.ofNat 64 e.prefixBytes.length,e.window.length⟩
def Buffers.arg (b : Buffers) (p : Profile) :=
  b.sp - (if p.stack = 8 then 88 else 32)
def Buffers.callPC (b : Buffers) (p : Profile) := b.entry + BitVec.ofNat 64 (branch p).off
def Buffers.resume (b : Buffers) (p : Profile) := b.callPC p + BitVec.ofNat 64 p.callLength
def Buffers.child (b : Buffers) (p : Profile) : RangesAdd.Registered.Layout :=
  ⟨b.state+128,b.arg p,(b.frame p).base,b.target,b.resume p⟩

structure Loan where
  readable : Address → Prop
  exclusive : Address → Prop
  ordinary : Address → Prop
  executable : Address → Prop
  concurrent : List (Region × Bool)

def Holds (m : ByteMemory) (r : Region) (bs : List UInt8) : Prop :=
  r.size = bs.length ∧ ∀ i (hi : i < bs.length), m (r.base.toNat+i) = bs[i]

structure Valid (p : Profile) (b : Buffers) (e : Incoming) (w : Loan) : Prop where
  stack : frameSize p ≤ b.sp.toNat
  aligned : b.state.toNat % 8 = 0 ∧ b.request.toNat % 8 = 0 ∧ b.sp.toNat % 16 = p.stack
  state : b.ram.Valid
  request : b.input.Valid
  frame : (b.stack p).Valid
  separated : b.ram.Disjoint b.input ∧ b.ram.Disjoint (b.stack p) ∧ b.input.Disjoint (b.stack p)
  loaded : ∀ r ∈ [b.entryText p e,b.code p,b.callee p],
    r.Valid ∧ b.ram.Disjoint r ∧ b.input.Disjoint r ∧ (b.stack p).Disjoint r ∧
    ∀ addr, r.Contains addr → w.executable addr
  distinct : (b.code p).Disjoint (b.callee p)
  returnPC : ¬ (b.code p).Contains b.ret ∧ ¬ (b.callee p).Contains b.ret
  reads : ∀ r ∈ [b.ram,b.input,b.stack p], ∀ x, r.Contains x → w.readable x ∧ w.ordinary x
  writes : ∀ r ∈ [b.ram,b.frame p], ∀ x, r.Contains x → w.exclusive x
  interference : ∀ pair ∈ w.concurrent, pair.1.Disjoint b.ram ∧ pair.1.Disjoint (b.stack p) ∧
    (pair.2 = true → pair.1.Disjoint b.input)

structure Loaded {p : Profile} (b : Buffers) (e : Incoming) (l ch : Load p)
    (m : ByteMemory) : Prop where
  pc : l.actualEntry = b.entry
  resume : b.ret = l.actualCall + BitVec.ofNat 64 p.callLength
  origin : l.linkedEntry = entry p
  incoming : e ∈ sites p
  call : l.linkedCall = BitVec.ofNat 64 e.pc
  slide : ch.slide = l.slide
  callee : ch.linkedEntry = RangesAdd.Registered.linkedEntry p
  nested : ch.linkedCall = childPC p
  target : ch.actualEntry = b.target
  setup : Holds m (b.entryText p e) e.window
  image : Holds m (b.code p) (text p)

structure Data (p : Profile) where
  b : Buffers
  e : Incoming
  loan : Loan
  load : Load p
  childLoad : Load p
  valid : Valid p b e loan
  m : ByteMemory
  s : StreamLost.State
  q : Request
  loaded : Loaded b e load childLoad m
  state : stateAt m b.state.toNat = s
  params : requestAt m b.request.toNat = q
  interval : q.first ≤ q.stop
  fin : q.fin = 0 ∨ q.fin = 1
  small : count m (b.state.toNat+128) ≤ 4
  ordered : wellFormed (active m (b.state.toNat+128))

structure Public where
  b : Buffers
  reset : Bool
  finAcked : Bool
  acknowledged : Address
  q : Request
  entries : List RangesAdd.Interval

def Public.range (k : Public) : RangesAdd.Request :=
  ⟨⟨if k.q.first < k.acknowledged then k.acknowledged else k.q.first,k.q.stop⟩,4⟩
def Public.needed (k : Public) := !k.reset && decide (k.range.incoming.start < k.q.stop)
def Public.retry (k : Public) := !k.reset && k.q.fin != 0 && !k.finAcked

variable {p : Profile}
def Data.key (d : Data p) : Public :=
  ⟨d.b,d.s.reset,d.s.acks.getLsbD 63,d.s.acknowledged,d.q,active d.m (d.b.state.toNat+128)⟩
def Data.output (d : Data p) := update d.m d.b.state.toNat d.s d.q
def Data.outside (d : Data p) (a : Nat) :=
  a < (d.b.frame p).base.toNat ∨ d.b.sp.toNat ≤ a

/-- A child trace is a completed execution of the registered function with
    exactly the public request and loss-list values of the caller. -/
def Nested (f : RangesAdd.Registered.Model p) (k : Public) (es : List Obs) : Prop :=
  if k.needed then
    ∃ l c t, RangesAdd.Registered.Entered f l c ∧
      f.layout l c = k.b.child p ∧
      RangesAdd.requestAt (f.before c) (k.b.arg p).toNat = k.range ∧
      active (f.before c) (k.b.state+128).toNat = k.entries ∧
      RangesAdd.Registered.Runs f l c es t ∧ f.complete l c t
  else es = []

structure Model (p : Profile) where
  State : Type
  Call : Type
  Event : Type
  data : Call → Data p
  initial : Call → State
  advance : Call → State → Option State
  stop : Call → State → Prop
  bytes : Call → State → ByteMemory
  status : State → Option Address
  abi : Call → State → Prop
  frame : Call → State → Prop
  child : RangesAdd.Registered.Model p
  trace : Public → List Obs → List Event
  checked : Call → State → List Event → Prop

variable (m : Model p)

def Returned (c : m.Call) (t : m.State) := First (m.advance c) (m.stop c) (m.initial c) t

structure Gives (c : m.Call) (t : m.State) : Prop where
  status : m.status t = some 0
  bytes : ∀ a, (m.data c).outside a → m.bytes c t a = (m.data c).output a
  small : count (m.bytes c t) ((m.data c).b.state.toNat+128) ≤ 4
  ordered : wellFormed (active (m.bytes c t) ((m.data c).b.state.toNat+128))

structure Witness (c : m.Call) (t : m.State) (es : List m.Event) : Prop where
  first : Returned m c t
  checked : m.checked c t es
  trace : ∃ child, Nested m.child (m.data c).key child ∧ es = m.trace (m.data c).key child
  bound : es.length ≤ 312
  abi : m.abi c t
  frame : m.frame c t
  result : Gives m c t

def Total := ∀ c, ∃ t es, Witness m c t es
def Every := ∀ c t, Returned m c t → ∃ es, Witness m c t es
def MatchReference (c : m.Call) (t : m.State) :=
  let d := m.data c
  let expected := StreamLost.reference d.m d.b.state.toNat d.b.request.toNat
  m.status t = some expected.1.toBitVec ∧
    ∀ a, d.outside a → m.bytes c t a = expected.2 a
def Results := ∀ c t, Returned m c t → Gives m c t ∧ MatchReference m c t
def Rollback := ∀ c t, Returned m c t → m.status t ≠ some 0 →
  ∀ a, (m.data c).outside a → m.bytes c t a = (m.data c).m a
def Independent := ∀ c d, (m.data c).key = (m.data d).key →
  ∀ t u, Returned m c t → Returned m d u →
    m.status t = m.status u ∧
    active (m.bytes c t) ((m.data c).b.state.toNat+128) =
    active (m.bytes d u) ((m.data d).b.state.toNat+128)
def Observation {α : Type} (project : List m.Event → α) := ∀ c d,
  (m.data c).key = (m.data d).key → ∀ t u, Returned m c t → Returned m d u →
    ∃ es fs, Witness m c t es ∧ Witness m d u fs ∧ project es = project fs

def requirements : Quic.Baseline.Requirements where
  image := image p
  referenceStatus := Results m
  sufficientCapacity := Results m
  referenceOutput := Results m
  priorContentsIndependent := Independent m
  rollback := Rollback m
  commitPropagation := Results m ∧ Every m
  memoryBounds := Every m
  resourceOwnership := Results m ∧ Every m
  lifetime := Every m
  noBorrowedPendingAccess := Every m
  cancellationSafety := Every m
  noDoubleRelease := Results m ∧ Every m
  transferredObligations := Results m ∧ Every m
  calleePreconditions := StreamLost.Linked.Registered p ∧ Quic.Baseline.Equal (RangesAdd.Registered.requirements m.child) ∧ Every m
  callingConvention := Every m
  concurrency := Every m
  memoryOrdering := Every m
  terminationAndBounds := Total m ∧ Every m
  progressAssumptions := Total m
  confidentialityClassification := Observation m id
  publicControlAndAddresses := Observation m id
  callerConfidentialityObligations := Observation m id
  timingModel := ∀ cost : m.Event → Nat, Observation m (fun es => (es.map cost).sum)
  permittedDisclosure := Results m ∧ Observation m id
  otherTimingClaims := ∀ cost : m.Event → Nat, Observation m (fun es => (es.map cost).sum)
  interactionReference := Every m
  effectPaths := Every m
  queuedOwnership := Every m
  integrationClaims := Every m

end Quic.StreamLoss.Registered
