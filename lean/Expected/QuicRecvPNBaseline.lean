import Expected.QuicRecvPNContract
import Expected.QuicRecvPNLinked

namespace Quic.RecvPN

open Quic.Baseline
open Quic.Put24.Contract (Profile Load AllowsConcurrent)
open Linked (addr retPC)

abbrev Word := BitVec 64

structure Layout where
  space : Region
  packet : Region
  seen : Region

def Layout.spaceRegion (b : Layout) : Region := ⟨b.space.base, spaceSize⟩
def Layout.packetRegion (b : Layout) : Region := ⟨b.packet.base, 8⟩
def Layout.seenRegion (b : Layout) : Region := ⟨b.seen.base, 8⟩

def x86Profile : Profile → Bool
  | .linuxX86 | .windowsX86 | .macosX86 => true
  | _ => false

def privateStackSize (p : Profile) : Nat :=
  match p with
  | .linuxArm | .windowsArm | .macosArm => 112
  | .linuxRV => 128
  | _ => 96

def stackRegion (p : Profile) (sp : Address) : Region :=
  ⟨sp - BitVec.ofNat 64 (privateStackSize p), privateStackSize p + p.stack⟩

def localStack (p : Profile) (sp : Address) : Region :=
  ⟨(stackRegion p sp).base, privateStackSize p⟩

def codeRegions {p : Profile} (l : Load p) : List Region :=
  [⟨l.actualEntry, (Linked.recvCode p).bytes.length⟩,
   ⟨Linked.insertEntry l, (Linked.insertCode p).bytes.length⟩,
   ⟨Linked.removeEntry l, (Linked.removeCode p).bytes.length⟩]

def callerRegion {p : Profile} (l : Load p) : Region :=
  ⟨Linked.callerStart l, (Linked.callerCode p).length⟩

structure Geometry {p : Profile} (l : Load p) (b : Layout) (sp : Address) : Prop where
  extent : spaceSize ≤ b.space.size ∧ 8 ≤ b.packet.size ∧ 8 ≤ b.seen.size
  valid : ∀ r ∈ [b.space, b.packet, b.seen, stackRegion p sp, callerRegion l] ++ codeRegions l,
    r.Valid
  aligned : b.space.base.toNat % 8 = 0 ∧ b.packet.base.toNat % 8 = 0 ∧ b.seen.base.toNat % 8 = 0
  stackBase : privateStackSize p ≤ sp.toNat
  stackAligned : sp.toNat % 16 = if x86Profile p then 8 else 0
  callerBase : (Linked.binding p).callerPrefix ≤ l.actualCall.toNat
  separate : List.Pairwise Region.Disjoint
    ([b.space, b.packet, b.seen, stackRegion p sp, callerRegion l] ++ codeRegions l)
  continuation : (callerRegion l).Contains (retPC l)

def ActiveBorrows {p : Profile} (l : Load p) (b : Layout) (sp : Address) :
    List (Region × Bool) :=
  [(b.spaceRegion, true), (b.packetRegion, false), (b.seenRegion, true),
   (localStack p sp, true), (callerRegion l, false)] ++
     (codeRegions l).map (·, false)

def Borrowed {p : Profile} (l : Load p) (b : Layout) (sp : Address)
    (outside : List (Region × Bool)) : Prop :=
  ∀ own ∈ ActiveBorrows l b sp, ∀ other ∈ outside,
    AllowsConcurrent own.1 other.1 own.2 other.2

structure Access where
  pc : Address
  fetch : Address
  fetchWidth : Nat
  read : Option (Address × Nat)
  write : Option (Address × Nat)
  deriving DecidableEq

def Fits (r : Region) (a : Address) (n : Nat) : Prop :=
  r.base.toNat ≤ a.toNat ∧ a.toNat + n ≤ r.base.toNat + r.size

structure ACKMetadata where
  count : Nat
  pn : Nat
  ranges : List Range
  deriving DecidableEq

def ackMetadata (bytes : ByteMemory) (space pn : Address) : ACKMetadata :=
  let count := readWord bytes (space.toNat + countOffset)
  ⟨count, readWord bytes pn.toNat,
   if count ≤ capacity then decode bytes space.toNat count else []⟩

structure Public where
  entry : Address
  call : Address
  stack : Address
  space : Address
  packet : Address
  seen : Address
  ack : ACKMetadata
  deriving DecidableEq

def publicKey {p : Profile} (l : Load p) (sp : Address) (b : Layout) (bytes : ByteMemory) : Public :=
  ⟨l.actualEntry, l.actualCall, sp, b.space.base, b.packet.base, b.seen.base,
    ackMetadata bytes b.space.base b.packet.base⟩

def countRegion (b : Layout) : Region := ⟨addr b.space.base countOffset, 8⟩

def rangeRegion (b : Layout) (count : Nat) : Region :=
  ⟨addr b.space.base rangesOffset, 16 * count⟩

def Permitted {p : Profile} (l : Load p) (b : Layout) (sp : Address) (count : Nat)
    (event : Access) : Prop :=
  (∃ r ∈ codeRegions l, Fits r event.fetch event.fetchWidth ∧ r.Contains event.pc) ∧
  (match event.read with
   | none => True
   | some (a, n) => Fits (stackRegion p sp) a n ∨ Fits b.packetRegion a n ∨
      Fits (countRegion b) a n ∨ (count ≤ capacity ∧ Fits (rangeRegion b count) a n)) ∧
  (match event.write with
   | none => True
   | some (a, n) => Fits (localStack p sp) a n ∨ Fits b.seenRegion a n ∨
      Fits (countRegion b) a n ∨ Fits (rangeRegion b capacity) a n)

inductive Helper where
  | insert | remove

structure Call where
  helper : Helper
  target : Address
  caller : Address
  link : Address
  stack : Address
  space : Address
  indexPtr : Address
  packetPtr : Address
  count : Nat
  index : Nat
  pn : Nat

def CallReady {p : Profile} (l : Load p) (b : Layout) (sp : Address)
    (input : ACKMetadata) (call : Call) : Prop :=
  call.space = b.space.base ∧ call.count = input.count ∧
  call.count ≤ capacity ∧ call.stack.toNat % 16 = (if x86Profile p then 8 else 0) ∧
  call.indexPtr.toNat % 8 = 0 ∧ Fits (localStack p sp) call.indexPtr 8 ∧
  match call.helper with
  | .insert =>
    call.target = Linked.insertEntry l ∧ call.caller = Linked.insertCall l ∧
    call.link = addr (Linked.insertCall l) p.callLength ∧ call.index ≤ call.count ∧
    call.packetPtr.toNat % 8 = 0 ∧ Fits (localStack p sp) call.packetPtr 8 ∧ call.pn = input.pn
  | .remove =>
    call.target = Linked.removeEntry l ∧ call.caller = Linked.removeCall l ∧
    call.link = addr (Linked.removeCall l) p.callLength ∧ call.index < call.count

structure Model (p : Profile) where
  State : Type
  layout : State → Layout
  stack : State → Address
  outside : State → List (Region × Bool)
  byte : State → Address → BitVec 8
  status : State → Word
  entry : Load p → State → Prop
  run : Load p → State → List Access → List Call → State → Prop
  abi : Load p → State → State → Prop
  stable : State → State → Prop

def bytes {p : Profile} (m : Model p) (s : m.State) : ByteMemory :=
  fun a => UInt8.ofBitVec (m.byte s (BitVec.ofNat 64 a))

def view {p : Profile} (m : Model p) (s : m.State) : ACKMetadata :=
  ackMetadata (bytes m s) (m.layout s).space.base (m.layout s).packet.base

def key {p : Profile} (m : Model p) (l : Load p) (s : m.State) : Public :=
  publicKey l (m.stack s) (m.layout s) (bytes m s)

def outcome {p : Profile} (m : Model p) (s : m.State) : Outcome :=
  result (bytes m s) (m.layout s).space.base.toNat (m.layout s).packet.base.toNat

def Across {p : Profile} (m : Model p)
    (property : Load p → m.State → List Access → List Call → m.State → Prop) : Prop :=
  ∀ l s events calls t, m.entry l s → m.run l s events calls t → property l s events calls t

def Refines {p : Profile} (m : Model p) (s t : m.State) : Prop :=
  ∀ a, ¬ (localStack p (m.stack s)).Contains a →
    m.byte t a = (memoryAfter (bytes m s) (m.layout s).space.base.toNat
      (m.layout s).seen.base.toNat (outcome m s) a.toNat).toBitVec

def Rollback {p : Profile} (m : Model p) (s t : m.State) : Prop :=
  m.status t ≠ 0 → ∀ a, ¬ (localStack p (m.stack s)).Contains a → m.byte t a = m.byte s a

def ConfidentialTrace {p : Profile} (m : Model p) : Prop :=
  ∀ l l' s s' es es' calls calls' t t', m.entry l s → m.entry l' s' →
    m.run l s es calls t → m.run l' s' es' calls' t' → key m l s = key m l' s' → es = es'

def WrittenBy (events : List Access) (a : Address) : Prop :=
  ∃ event ∈ events, ∃ x n, event.write = some (x, n) ∧ (Region.mk x n).Contains a

def Independent {p : Profile} (m : Model p) : Prop :=
  ∀ l l' s s' es es' calls calls' t t', m.entry l s → m.entry l' s' →
    m.run l s es calls t → m.run l' s' es' calls' t' → key m l s = key m l' s' →
    m.status t = m.status t' ∧ ∀ a, WrittenBy es a →
      ¬ (localStack p (m.stack s)).Contains a → m.byte t a = m.byte t' a

def Safe {p : Profile} (m : Model p) : Prop :=
  Across m fun l s es _ t => Borrowed l (m.layout s) (m.stack s) (m.outside s) ∧
    (∀ e ∈ es, Permitted l (m.layout s) (m.stack s) (view m s).count e) ∧ m.stable s t

def Terminates {p : Profile} (m : Model p) : Prop :=
  (∀ l s, m.entry l s → ∃ es calls t, m.run l s es calls t) ∧
    Across m fun _ _ es calls _ => es.length ≤ 512 ∧ calls.length ≤ 1

def duration (charge : Nat) (cost : Access → Nat) (trace : List Access) : Nat :=
  trace.length * charge + (trace.map cost).sum

def PublicTiming {p : Profile} (m : Model p) : Prop :=
  ∀ l l' s s' es es' calls calls' t t', m.entry l s → m.entry l' s' →
    m.run l s es calls t → m.run l' s' es' calls' t' → key m l s = key m l' s' →
    ∀ charge cost, duration charge cost es = duration charge cost es'

def requirements {p : Profile} (m : Model p) : Requirements :=
  let data := Across m (fun _ s _ _ t => Refines m s t)
  let rollback := Across m (fun _ s _ _ t => Rollback m s t)
  let internal := Across m (fun l _ es _ _ => ∀ e ∈ es,
    ∃ r ∈ codeRegions l, Fits r e.fetch e.fetchWidth ∧ r.Contains e.pc)
  { image := (Linked.recvCode p).bytes ++ (Linked.insertCode p).bytes ++ (Linked.removeCode p).bytes
    referenceStatus := Across m fun _ s _ _ t => m.status t = (status (outcome m s)).toBitVec
    sufficientCapacity := Across m fun _ s _ _ t => m.status t = if (view m s).count ≤ capacity then 0 else 2
    referenceOutput := data
    priorContentsIndependent := Independent m
    rollback := rollback
    commitPropagation := data ∧ rollback
    memoryBounds := Safe m
    resourceOwnership := Safe m ∧ internal
    lifetime := Terminates m ∧ internal
    noBorrowedPendingAccess := internal
    cancellationSafety := internal
    noDoubleRelease := internal
    transferredObligations := internal
    calleePreconditions := Across m fun l s _ calls _ =>
      ∀ c ∈ calls, CallReady l (m.layout s) (m.stack s) (view m s) c
    callingConvention := Across m fun l s _ _ t => m.abi l s t
    concurrency := Safe m ∧ internal
    memoryOrdering := Safe m ∧ internal
    terminationAndBounds := Terminates m
    progressAssumptions := Terminates m ∧ internal
    confidentialityClassification := data ∧ ConfidentialTrace m
    publicControlAndAddresses := ConfidentialTrace m
    callerConfidentialityObligations := ConfidentialTrace m
    timingModel := PublicTiming m
    permittedDisclosure := data ∧ ConfidentialTrace m
    otherTimingClaims := PublicTiming m
    interactionReference := internal
    effectPaths := data ∧ rollback ∧ internal
    queuedOwnership := internal
    integrationClaims := internal }

end Quic.RecvPN
