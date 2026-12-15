import Expected.QuicHistoryReservePublic
import Expected.QuicSetLossTimerRFCPath

namespace Quic.HistoryReserve.Registered

open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (First)

def allocSize : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 226
  | .linuxRV => 232
  | _ => 232

def freeSize : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 208
  | .linuxRV => 196
  | _ => 240

def Buffers.allocText (b : Buffers) (p : Profile) : Region := ⟨b.allocator,allocSize p⟩
def Buffers.freeText (b : Buffers) (p : Profile) : Region := ⟨b.release,freeSize p⟩
def Buffers.images (b : Buffers) (p : Profile) :=
  [b.code p,b.allocText p,b.freeText p]

def Buffers.entryText (b : Buffers) (p : Profile) : Region :=
  ⟨b.ret - BitVec.ofNat 64 p.callLength - BitVec.ofNat 64 (setup p).length,(invocation p).length⟩

structure Loan where
  readable : Address → Prop
  exclusive : Address → Prop
  ordinary : Address → Prop
  executable : Address → Prop
  concurrent : List (Region × Bool)

def Offset (v : Address) (n : Nat) := v + BitVec.ofNat 64 n

def Matches (m : Bytes) (r : Region) (d : Bytes) :=
  ∀ i < r.size, m (r.base.toNat+i) = d i

def Holds (read : Address → BitVec 8) (r : Region) (bs : List UInt8) :=
  r.size = bs.length ∧ ∀ i (hi : i < bs.length), read (Offset r.base i) = bs[i].toBitVec

structure Valid (p : Profile) (b : Buffers) (a : Input) (w : Loan) : Prop where
  profile : a.profile = platform p
  size : b.extent = a.bytes
  stack : frameSize p ≤ b.sp.toNat
  aligned : b.state.toNat % 8 = 0 ∧ b.request.toNat % 8 = 0 ∧ b.sp.toNat % 16 = p.stack
  state : b.ram.Valid
  request : b.input.Valid
  frame : (b.stack p).Valid
  separated : b.ram.Disjoint b.input ∧ b.ram.Disjoint (b.stack p) ∧ b.input.Disjoint (b.stack p)
  loaded : ∀ r ∈ b.entryText p :: b.images p,
    r.Valid ∧ b.ram.Disjoint r ∧ b.input.Disjoint r ∧ (b.stack p).Disjoint r ∧
    ∀ addr, r.Contains addr → w.executable addr
  distinct : (b.images p).Pairwise Region.Disjoint
  returnPC : ∀ r ∈ b.images p, ¬ r.Contains b.ret
  reads : ∀ r ∈ [b.ram,b.input,b.stack p], ∀ x, r.Contains x → w.readable x ∧ w.ordinary x
  writes : ∀ r ∈ [b.ram,b.frame p], ∀ x, r.Contains x → w.exclusive x
  interference : ∀ pair ∈ w.concurrent, pair.1.Disjoint b.ram ∧ pair.1.Disjoint (b.stack p) ∧
    (pair.2 = true → pair.1.Disjoint b.input)

structure Loaded {p : Profile} (b : Buffers) (l al fr : Load p)
    (read : Address → BitVec 8) : Prop where
  pc : l.actualEntry = b.entry
  resume : b.ret = Offset l.actualCall p.callLength
  origin : l.linkedEntry = entry p
  call : l.linkedCall = BitVec.ofNat 64 (site p).site
  allocation : SameImage l .alloc al
  release : SameImage l .free fr
  allocatorPC : al.actualEntry = b.allocator
  releasePC : fr.actualEntry = b.release
  incoming : Holds read (b.entryText p) (invocation p)
  image : Holds read (b.code p) (text p)

structure Data (p : Profile) where
  b : Buffers
  a : Input
  l : Layout a
  loan : Loan
  load : Load p
  allocLoad : Load p
  freeLoad : Load p
  valid : Valid p b a loan

structure EntryBytes {p : Profile} (d : Data p) (read : Address → BitVec 8) (m : Bytes) : Prop where
  loaded : Loaded d.b d.load d.allocLoad d.freeLoad read
  state : Matches m d.b.ram d.a.readByte
  conn : readLE m d.b.request.toNat 8 = d.a.connection.start
  slots : readLE m (d.b.request.toNat+8) 8 = d.a.requestSlots

def Data.key {p : Profile} (d : Data p) := publicKey d.b d.l
def Data.arguments {p : Profile} (d : Data p) : Σ a : Input, Layout a := ⟨d.a,d.l⟩
def limit (a : Input) := 4352 + 32*a.ring.length + 64*a.history.entries.length

structure Model (p : Profile) where
  State : Type
  Call : Type
  Event : Type
  data : Call → Data p
  initial : Call → State
  advance : Call → State → Option State
  stop : Call → State → Prop
  bytes : Call → State → Bytes
  status : State → Option Address
  abi : Call → State → Prop
  frame : Call → State → Prop
  children : Prop
  checked : Call → State → List Event → Prop

variable {p : Profile} (m : Model p)

def Returned (c : m.Call) (t : m.State) := First (m.advance c) (m.stop c) (m.initial c) t

def Gives (c : m.Call) (t : m.State) (r : Result) : Prop :=
  m.status t = some (BitVec.ofNat 64 r.status) ∧ Matches (m.bytes c t) (m.data c).b.ram r.bytes

structure Witness (c : m.Call) (t : m.State) (es : List m.Event) : Prop where
  first : Returned m c t
  checked : m.checked c t es
  bound : es.length ≤ limit (m.data c).a
  abi : m.abi c t
  frame : m.frame c t
  result : ∃ k r, Outcome (m.data c).l k r ∧ Gives m c t r

def Total := ∀ c, ∃ t es, Witness m c t es
def Every := ∀ c t, Returned m c t → ∃ es, Witness m c t es
def Results := ∀ c t, Returned m c t → ∃ k r, Outcome (m.data c).l k r ∧ Gives m c t r
def Rollback := ∀ c t, Returned m c t → m.status t ≠ some 0 →
  Matches (m.bytes c t) (m.data c).b.ram (m.data c).a.readByte
def Independent := ∀ c d, (m.data c).arguments = (m.data d).arguments →
  ∀ t u, Returned m c t → Returned m d u →
    ∃ k r, Outcome (m.data c).l k r ∧ Outcome (m.data d).l k r ∧ Gives m c t r ∧ Gives m d u r
def Observation {α : Type} (project : List m.Event → α) := ∀ c d,
  (m.data c).key = (m.data d).key → ∀ t u, Returned m c t → Returned m d u →
    ∃ es fs, Witness m c t es ∧ Witness m d u fs ∧ project es = project fs

def requirements : Quic.Baseline.Requirements where
  image := text p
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
  calleePreconditions := bound p = true ∧ m.children ∧ Every m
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

end Quic.HistoryReserve.Registered
