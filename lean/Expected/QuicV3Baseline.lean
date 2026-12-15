import Expected.QuicV3Images
import Expected.QuicLookupLayout
import Expected.QuicSetLossTimerRFCPath
import Requirements.QuicVget
import Reference.QuicV3

namespace Quic.V3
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
  packet : Address
  bounds : Address
  output : Address
  first : Nat
  stop : Nat

namespace Args
variable (a : Args)
def bytes : Region := ⟨a.packet,a.stop⟩
def header : Region := ⟨a.bounds,16⟩
def result : Region := ⟨a.output,32⟩
def stack (p : Profile) : Region := ⟨a.sp,p.stack⟩
def code (p : Profile) : Region := ⟨a.entry,(Linked.text p).length⟩
def source (p : Profile) (e : Incoming) : Region :=
  ⟨a.ret - BitVec.ofNat 64 p.callLength - BitVec.ofNat 64 e.prefixBytes.length,e.window.length⟩
def slot (n : Nat) := atByte a.output (8*n)
def byte (i : Nat) := atByte a.packet i
def input (f : Address → BitVec 8) :=
  Vget.wireBytes (BitVec.ofNat 64 (a.stop-a.first)) f (a.byte a.first)
end Args

structure Data (p : Profile) where
  a : Args
  l : Load p
  e : Incoming
  loan : Loan
  site : e ∈ Linked.sites p
  origin : l.linkedEntry = Linked.entry p
  call : l.linkedCall = BitVec.ofNat 64 e.pc
  pc : l.actualEntry = a.entry
  resume : a.ret = atByte l.actualCall p.callLength
  ordered : a.first ≤ a.stop
  cap : a.stop < 2^64
  aligned : a.packet.toNat % 8 = 0 ∧ a.bounds.toNat % 8 = 0 ∧
    a.output.toNat % 8 = 0 ∧ a.sp.toNat % 16 = p.stack
  packet : a.bytes.Valid
  bounds : a.header.Valid
  output : a.result.Valid
  stack : a.sp.toNat + p.stack < 2^64
  disjoint : ∀ r ∈ [a.bytes,a.header,a.stack p], r.Disjoint a.result
  text : ∀ r ∈ [a.code p,a.source p e], r.Valid ∧ r.Disjoint a.result ∧
    ∀ x, r.Contains x → loan.executable x
  ret : ¬ (a.code p).Contains a.ret
  reads : ∀ r ∈ [a.bytes,a.header,a.stack p], ∀ x, r.Contains x → loan.readable x ∧ loan.ordinary x
  writes : ∀ x, a.result.Contains x → loan.exclusive x ∧ loan.ordinary x
  concurrent : ∀ pair ∈ loan.concurrent, pair.1.Disjoint a.result ∧
    (pair.2 = true → ∀ r ∈ [a.bytes,a.header,a.stack p,a.code p,a.source p e], pair.1.Disjoint r)

structure Loaded (d : Data p) (f : Address → BitVec 8) (word : Address → Address) : Prop where
  source : Holds f (d.a.source p d.e).base d.e.window
  code : Holds f d.a.entry (Linked.text p)
  first : word d.a.bounds = BitVec.ofNat 64 d.a.first
  stop : word (d.a.bounds+8) = BitVec.ofNat 64 d.a.stop

def CanRead (p : Profile) (a : Args) (v : Address) (n : Nat) :=
  (n = 8 ∧ (v = a.bounds ∨ v = a.bounds+8 ∨ (p.stack = 8 ∧ v = a.sp))) ∨
  (n = 1 ∧ ∃ i, a.first ≤ i ∧ i < a.stop ∧ v = a.byte i)

def CanWrite (a : Args) (v : Address) (n : Nat) :=
  n = 8 ∧ ∃ j, j < 4 ∧ v = a.slot j

/-- The public projection stops as soon as a field is absent or truncated. -/
def selectors (a : Args) (f : Address → BitVec 8) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, i =>
    if i < a.stop then
      let n := 2 ^ ((f (a.byte i)).toNat / 64)
      n :: selectors a f k (i+n)
    else []

def Published (a : Args) (word : Address → Address) (vs : List Address) :=
  ∀ j (hj : j < vs.length), word (a.slot j) = vs[j]

structure Model (p : Profile) where
  State : Type
  Call : Type
  data : Call → Data p
  initial : Call → State
  advance : Call → State → Option State
  stop : Call → State → Prop
  status : State → Option Address
  read : Call → State → Address → BitVec 8
  word : Call → State → Address → Address
  abi : Call → State → Prop
  frame : Call → State → Prop
  route : Call → State → List Obs → State → Prop

variable (m : Model p)
def Returned (c : m.Call) (t : m.State) := First (m.advance c) (m.stop c) (m.initial c) t
def args (c : m.Call) := (m.data c).a
def bytesAt (c : m.Call) := m.read c (m.initial c)
def expected (c : m.Call) := reference (args m c).first ((args m c).input (bytesAt m c))

def Gives (c : m.Call) (t : m.State) :=
  match expected m c with
  | .ok (vs,next) => vs.length = 3 ∧ next ≤ (args m c).stop ∧ m.status t = some 0 ∧
      Published (args m c) (m.word c t) (vs ++ [BitVec.ofNat 64 next])
  | .error code => code = 2 ∧ m.status t = some 2

structure Witness (c : m.Call) (t : m.State) (es : List Obs) : Prop where
  first : Returned m c t
  path : m.route c (m.initial c) es t
  bound : es.length ≤ 320
  abi : m.abi c t
  frame : m.frame c t
  result : Gives m c t
  enough : (args m c).first + 24 ≤ (args m c).stop → m.status t = some 0

def Total := ∀ c, ∃ t es, Witness m c t es
def Every := ∀ c t, Returned m c t → ∃ es, Witness m c t es
def Results := ∀ c t, Returned m c t → Gives m c t ∧ m.frame c t
def Rollback := ∀ c t, Returned m c t → m.status t ≠ some 0 → m.frame c t

def Public (c d : m.Call) :=
  args m c = args m d ∧
  selectors (args m c) (bytesAt m c) 3 (args m c).first =
    selectors (args m d) (bytesAt m d) 3 (args m d).first

def Independent := ∀ c d, (args m c).first = (args m d).first →
  (args m c).input (bytesAt m c) = (args m d).input (bytesAt m d) →
  ∀ t u, Returned m c t → Returned m d u → m.status t = m.status u ∧
    (m.status t = some 0 → ∀ j, j < 4 →
      m.word c t ((args m c).slot j) = m.word d u ((args m d).slot j))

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

end Quic.V3
