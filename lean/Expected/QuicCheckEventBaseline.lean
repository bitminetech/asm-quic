import Expected.QuicCheckEventImages
import Expected.QuicLookupLayout
import Expected.QuicSetLossTimerRFCPath
import Reference.QuicCheckEvent

namespace Quic.CheckEvent
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.StreamLost.Linked (Incoming)
open Quic.Slot.Registered (Obs)
open Quic.Lookup (Loan Holds atByte)
open Quic.SetLossTimer.RFC9002 (First)
variable {p : Profile}

structure Args where
  entry : Address
  ret : Address
  sp : Address
  event : Address
  room : Address
  output : Address
  count : Nat

namespace Args
variable (a : Args)
def bytes : Region := ⟨a.event,a.count⟩
def header : Region := ⟨a.room,8⟩
def result : Region := ⟨a.output,8⟩
def frame : Region := ⟨a.sp - 16,16⟩
def stack (p : Profile) : Region := ⟨a.sp - 16,16 + p.stack⟩
def code (p : Profile) : Region := ⟨a.entry,(Linked.image p).length⟩
def callee (p : Profile) : Region := ⟨a.entry - 48,(Linked.addressImage p).length⟩
def source (p : Profile) (e : Incoming) : Region :=
  ⟨a.ret - BitVec.ofNat 64 p.callLength - BitVec.ofNat 64 e.prefixBytes.length,e.window.length⟩
def fields (word : Address → Address) : Fields := fun off => word (atByte a.event off)
end Args

/-- The loader maps both direct calls and the address checker with the
same slide. The register and memory state at either transfer is a proof
obligation, separate from these relocation coordinates. -/
structure Link (p : Profile) (a : Args) (caller : Load p) where
  nested : Load p
  site : Incoming
  member : site ∈ Linked.outgoing p
  origin : nested.linkedEntry = Linked.entry p - 48
  callee : nested.actualEntry = a.entry - 48
  call : nested.linkedCall = BitVec.ofNat 64 site.pc
  slide : nested.slide = caller.slide
  address : nested.actualCall = atByte a.entry (site.pc - (Linked.entry p).toNat)

structure Data (p : Profile) where
  a : Args
  l : Load p
  e : Incoming
  datagram : Link p a l
  dial : Link p a l
  sites : Linked.outgoing p = [datagram.site,dial.site]
  loan : Loan
  site : e ∈ Linked.sites p
  origin : l.linkedEntry = Linked.entry p
  call : l.linkedCall = BitVec.ofNat 64 e.pc
  pc : l.actualEntry = a.entry
  resume : a.ret = atByte l.actualCall p.callLength
  cap : a.count < 2^64
  aligned : a.event.toNat % 8 = 0 ∧ a.room.toNat % 8 = 0 ∧
    a.output.toNat % 8 = 0 ∧ a.sp.toNat % 16 = p.stack
  event : a.bytes.Valid
  room : a.header.Valid
  output : a.result.Valid
  stack : 16 ≤ a.sp.toNat ∧ a.sp.toNat + p.stack < 2^64
  placed : 48 ≤ a.entry.toNat
  disjoint : ∀ r ∈ [a.bytes,a.header,a.stack p], r.Disjoint a.result
  separated : ∀ r ∈ [a.bytes,a.header], r.Disjoint (a.stack p)
  text : ∀ r ∈ [a.code p,a.callee p,a.source p e], r.Valid ∧ r.Disjoint a.result ∧
    r.Disjoint (a.stack p) ∧ ∀ x, r.Contains x → loan.executable x
  ret : ∀ r ∈ [a.code p,a.callee p], ¬ r.Contains a.ret
  reads : ∀ r ∈ [a.bytes,a.header,a.stack p], ∀ x, r.Contains x → loan.readable x ∧ loan.ordinary x
  writes : ∀ r ∈ [a.result,a.frame], ∀ x, r.Contains x → loan.exclusive x ∧ loan.ordinary x
  concurrent : ∀ pair ∈ loan.concurrent, pair.1.Disjoint a.result ∧ pair.1.Disjoint (a.stack p) ∧
    (pair.2 = true → ∀ r ∈ [a.bytes,a.header,a.code p,a.callee p,a.source p e], pair.1.Disjoint r)

structure Loaded (d : Data p) (f : Address → BitVec 8) (word : Address → Address) : Prop where
  source : Holds f (d.a.source p d.e).base d.e.window
  code : Holds f d.a.entry (Linked.image p)
  callee : Holds f (d.a.entry - 48) (Linked.addressImage p)
  room : word d.a.room = BitVec.ofNat 64 d.a.count

def CanRead (p : Profile) (a : Args) (v : Address) (n : Nat) :=
  (n = 8 ∧ (v = a.room ∨ (p.stack = 8 ∧ v = a.sp) ∨
    ∃ i, i % 8 = 0 ∧ i + 8 ≤ a.count ∧ v = atByte a.event i)) ∨
  (∃ i, i + n ≤ 16 ∧ 0 < n ∧ v = atByte (a.sp-16) i)

def CanWrite (a : Args) (v : Address) (n : Nat) :=
  (n = 8 ∧ v = a.output) ∨ (∃ i, i + n ≤ 16 ∧ 0 < n ∧ v = atByte (a.sp-16) i)

/-- Only fields reached by validation are visible to control flow.
No addresses, identity bytes or stream data enter the projection. -/
def control (r : Nat) (f : Fields) : List Word :=
  let n := (f 0).toNat
  if 16 ≤ r then
    f 0 :: (if 16 ≤ n ∧ n % 8 = 0 ∧ n ≤ r then
      f 8 :: (match (f 8).toNat with
        | 1 => if 64 ≤ n then [f 56] else []
        | 2 => if n = 120 then [f 64] else []
        | 4 => if 32 ≤ n then [f 24] else []
        | 6 | 7 => if n = 32 then [f 24] else []
        | _ => [])
      else [])
  else []

structure Model (p : Profile) where
  Call : Type
  State : Type
  data : Call → Data p
  initial : Call → State
  advance : Call → State → Option State
  stop : Call → State → Prop
  status : State → Option Address
  word : Call → State → Address → Address
  abi : Call → State → Prop
  frame : Call → State → Prop
  route : Call → State → List Obs → State → Prop

variable (m : Model p)
def Returned (c : m.Call) (t : m.State) := First (m.advance c) (m.stop c) (m.initial c) t
def args (c : m.Call) := (m.data c).a
def inputs (c : m.Call) := (args m c).fields (m.word c (m.initial c))
def fields (c : m.Call) := bounded (args m c).count (inputs m c)
def expected (c : m.Call) := reference (args m c).count (inputs m c)
def Gives (c : m.Call) (t : m.State) :=
  m.status t = some status ∧ m.word c t (args m c).output = expected m c ∧
    (expected m c = 0 ∨ expected m c = 1)

structure Witness (c : m.Call) (t : m.State) (es : List Obs) : Prop where
  first : Returned m c t
  path : m.route c (m.initial c) es t
  bound : es.length ≤ 96
  abi : m.abi c t
  frame : m.frame c t
  result : Gives m c t

def Total := ∀ c, ∃ t es, Witness m c t es
def Every := ∀ c t, Returned m c t → ∃ es, Witness m c t es
def Results := ∀ c t, Returned m c t → Gives m c t ∧ m.frame c t
def Rollback := ∀ c t, Returned m c t → m.status t ≠ some 0 → m.frame c t
def Public (c d : m.Call) :=
  args m c = args m d ∧
  control (args m c).count (fields m c) = control (args m d).count (fields m d)
def Independent := ∀ c d, (args m c).count = (args m d).count → fields m c = fields m d →
  ∀ t u, Returned m c t → Returned m d u → m.status t = m.status u ∧
    m.word c t (args m c).output = m.word d u (args m d).output

def Observation {α : Type} (project : List Obs → α) := ∀ c d,
  Public m c d → ∀ t u, Returned m c t → Returned m d u →
    ∃ es fs, Witness m c t es ∧ Witness m d u fs ∧ project es = project fs

def requirements : Quic.Baseline.Requirements where
  image := Linked.image p
  referenceStatus := Results m
  sufficientCapacity := Every m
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
  calleePreconditions := Linked.bound p = true ∧ Quic.Put24.Contract.LoadPreserved p ∧ Every m
  callingConvention := Every m
  concurrency := Every m
  memoryOrdering := Every m
  terminationAndBounds := Total m ∧ Every m
  progressAssumptions := Total m
  confidentialityClassification := Observation m id
  publicControlAndAddresses := Observation m id
  callerConfidentialityObligations := Observation m id
  timingModel := ∀ cost : Obs → Nat, Observation m (fun es => (es.map cost).sum)
  permittedDisclosure := Results m ∧ Observation m id
  otherTimingClaims := ∀ cost : Obs → Nat, Observation m (fun es => (es.map cost).sum)
  interactionReference := Every m
  effectPaths := Every m
  queuedOwnership := Every m
  integrationClaims := Every m

end Quic.CheckEvent
