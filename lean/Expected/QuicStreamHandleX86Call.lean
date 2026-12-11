import Expected.QuicStreamHandleX86
import Reference.QuicStreamHandle

namespace Quic.StreamHandle.X86_64

open X86 Quic.Baseline Quic.Put24.Contract
open Quic.Handle.Registered (StateLayout Input TraceEvent)

abbrev OS := Quic.Handle.X86_64.OS

def addNat (address : Address) (n : Nat) : Address := address + BitVec.ofNat 64 n

def Apart (a : Address) (an : Nat) (b : Address) (bn : Nat) : Prop :=
  ∀ i, i < an → ∀ j, j < bn → addNat a i ≠ addNat b j

def outerInput (s : Cpu) : Input :=
  ⟨s.mem.readSize .q (s.regs.rdi + 928), 352, s.regs.rsi - s.regs.rdi,
    (s.mem.readSize .d s.regs.rsi).setWidth 32⟩

def protectedStack (s : Cpu) : Address := s.regs.rsp - 32

structure Entry (os : OS) (outer inner : Load os.profile) (s : Cpu)
    extends SetupEntry outer.actualEntry s where
  readable : Address → Prop
  writable : Address → Prop
  executable : Address → Prop
  caller : Linked.Mounted os.profile outer s.mem.read
    (fun a n => ∀ i < n, executable (addNat a i))
  nestedEntry : inner.linkedEntry = Linked.calleeEntry os.profile
  nestedCall : inner.linkedCall = Linked.entry os.profile + BitVec.ofNat 64 (Linked.calleeCall os.profile)
  nestedSlide : inner.slide = outer.slide
  nestedActualEntry : inner.actualEntry = outer.actualEntry - 272
  nestedActualCall : inner.actualCall = outer.actualEntry + 38
  nestedCode : Quic.Handle.X86_64.memoryImage inner.actualEntry s.mem = Linked.calleeImage os.profile
  layout : StateLayout (outerInput s) s.regs.rdi (s.regs.rdi + 928) s.regs.rdx
  returnAddress : s.mem.readSize .q s.regs.rsp = outer.actualCall + 5
  returnCanonical : canonical (outer.actualCall + 5) = true
  innerReturnCanonical : canonical (outer.actualEntry + 43) = true
  directionClear : s.flags.df = false
  stackLimit : 32 ≤ s.regs.rsp.toNat
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackExtent : (Region.mk (protectedStack s) 40).Valid
  tableAligned : (s.regs.rdi + 928).toNat % 8 = 0
  streamAligned : s.regs.rsi.toNat % 8 = 0
  outputAligned : s.regs.rdx.toNat % 8 = 0
  tableExtent : (Region.mk (s.regs.rdi + 928) 8).Valid
  streamExtent : (Region.mk s.regs.rsi 4).Valid
  outputExtent : (Region.mk s.regs.rdx 8).Valid
  codeExtent : (Region.mk outer.actualEntry 48).Valid
  nestedExtent : (Region.mk inner.actualEntry 57).Valid
  nestedCanonical : ∀ i < 57, canonical (addNat inner.actualEntry i) = true
  tableReadable : ∀ i < 8, readable (addNat (s.regs.rdi + 928) i)
  streamReadable : ∀ i < 4, readable (addNat s.regs.rsi i)
  outputWritable : ∀ i < 8, writable (addNat s.regs.rdx i)
  stackReadable : ∀ i < 40, readable (addNat (protectedStack s) i)
  stackWritable : ∀ i < 32, writable (addNat (protectedStack s) i)
  wrapperExecutable : ∀ i < 48, executable (addNat outer.actualEntry i)
  nestedExecutable : ∀ i < 57, executable (addNat inner.actualEntry i)
  stackTable : Apart (s.regs.rdi + 928) 8 (protectedStack s) 32
  stackStream : Apart s.regs.rsi 4 (protectedStack s) 32
  stackCallee : Apart inner.actualEntry 57 (protectedStack s) 32
  outputTable : (Region.mk s.regs.rdx 8).Disjoint ⟨s.regs.rdi + 928, 8⟩
  outputStack : Apart (protectedStack s) 40 s.regs.rdx 8
  outputWrapper : Apart outer.actualEntry 48 s.regs.rdx 8
  outputCallee : Apart inner.actualEntry 57 s.regs.rdx 8

def CallTrace (os : OS) (outer inner : Load os.profile) (s : Cpu) : List TraceEvent :=
  setupTrace outer.actualEntry s ++ Quic.Handle.Registered.trace os.profile
    ⟨inner.actualEntry, s.regs.rdi + 928, frame s + 8, frame s, s.regs.rsi,
      s.regs.rdx, protectedStack s, outer.actualEntry + 43, true⟩ ++
    [(outer.actualEntry + 43, none, none), (outer.actualEntry + 47, some (s.regs.rsp,8), none)]

def Invocation (os : OS) (outer inner : Load os.profile) (s : Cpu)
    (events : List TraceEvent) (final : Cpu) : Prop :=
  ∃ headEvents middle suffix first last,
    headEvents.length = 9 ∧ suffix.length = 2 ∧
    Fetched outer.actualEntry s headEvents first ∧
    (Quic.Handle.X86_64.registered os).fetched inner first middle last ∧
    Fetched outer.actualEntry last suffix final ∧ events = headEvents ++ middle ++ suffix

def expectedResult (s : Cpu) : Address :=
  let i := outerInput s
  Quic.StreamHandle.result i.table i.slot i.generation

def Correct (os : OS) (outer inner : Load os.profile) (s : Cpu) (events : List TraceEvent) (t : Cpu) : Prop :=
  events = CallTrace os outer inner s ∧ t.ms = none ∧
  t.regs.rax = 0 ∧ t.rip = outer.actualCall + 5 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
  t.mem = (savedMemory s outer.actualEntry).writeSize .q s.regs.rdx (expectedResult s) ∧
  Quic.Handle.X86_64.nonvolatile t = Quic.Handle.X86_64.nonvolatile s ∧
  Quic.Handle.X86_64.ambient t = Quic.Handle.X86_64.ambient s ∧
  (∀ i < 8, t.mem.read (addNat s.regs.rdx i) =
    ((expectedResult s) >>> (8 * i)).setWidth 8) ∧
  (∀ a, (∀ i < 32, a ≠ addNat (protectedStack s) i) → (∀ i < 8, a ≠ addNat s.regs.rdx i) →
    t.mem.read a = s.mem.read a)

def CompleteExpected (os : OS) : Prop :=
  ∀ outer inner s, Entry os outer inner s →
    (∃ t, Invocation os outer inner s (CallTrace os outer inner s) t) ∧
    ∀ es t, Invocation os outer inner s es t → Correct os outer inner s es t

def All (os : OS) (p : ∀ (_outer _inner : Load os.profile), Cpu → List TraceEvent → Cpu → Prop) :
    Prop :=
  ∀ outer inner s es t, Entry os outer inner s → Invocation os outer inner s es t → p outer inner s es t

def Effects (s t : Cpu) : Prop :=
  ∀ a, (∀ i < 32, a ≠ addNat (protectedStack s) i) →
    (∀ i < 8, a ≠ addNat s.regs.rdx i) → t.mem.read a = s.mem.read a

def Output (s t : Cpu) : Prop :=
  ∀ i < 8, t.mem.read (addNat s.regs.rdx i) =
    ((expectedResult s) >>> (8 * i)).setWidth 8

def Abi {os : OS} (outer : Load os.profile) (s t : Cpu) : Prop :=
  t.ms = none ∧ t.rip = outer.actualCall + 5 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
    Quic.Handle.X86_64.nonvolatile t = Quic.Handle.X86_64.nonvolatile s ∧
    Quic.Handle.X86_64.ambient t = Quic.Handle.X86_64.ambient s

def MappedEvents (e : Entry os outer inner s) (events : List TraceEvent) : Prop :=
  ∀ event ∈ events,
    e.executable event.1 ∧
    (∀ a n, event.2.1 = some (a, n) → ∀ i < n, e.readable (addNat a i)) ∧
    (∀ a n, event.2.2 = some (a, n) → ∀ i < n, e.writable (addNat a i))

def WrittenWithin (s : Cpu) (events : List TraceEvent) : Prop :=
  ∀ event ∈ events, ∀ a n, event.2.2 = some (a,n) →
    ∀ i < n, (∃ j < 32, addNat a i = addNat (protectedStack s) j) ∨
      (∃ j < 8, addNat a i = addNat s.regs.rdx j)

def Interaction (os : OS) : Prop :=
  ∀ outer inner s es t, Entry os outer inner s → Invocation os outer inner s es t →
    WrittenWithin s es ∧ es = CallTrace os outer inner s

def PublicInputs {os : OS} (outer inner : Load os.profile) (s : Cpu) :=
  (outer.actualEntry, outer.actualCall, inner.actualEntry, s.regs.rdi, s.regs.rsi, s.regs.rdx, s.regs.rsp)

def SamePublic (os : OS) : Prop :=
  ∀ (outer inner : Load os.profile) s other,
    PublicInputs outer inner s = PublicInputs outer inner other →
    CallTrace os outer inner s = CallTrace os outer inner other

def Timing (os : OS) : Prop :=
  ∀ (cost : TraceEvent → Nat) (outer inner : Load os.profile) s other,
    PublicInputs outer inner s = PublicInputs outer inner other →
    ((CallTrace os outer inner s).map cost).sum = ((CallTrace os outer inner other).map cost).sum

def CalleeCondition (os : OS) : Prop :=
  ∀ outer inner s, Entry os outer inner s → ∃ first,
    Fetched outer.actualEntry s (setupTrace outer.actualEntry s) first ∧
    first.rip = inner.actualEntry ∧ first.ms = none ∧
    Quic.Handle.X86_64.memoryImage inner.actualEntry first.mem = Quic.Handle.Registered.image os.profile ∧
    first.mem.readSize .q first.regs.rsp = inner.actualCall + 5 ∧
    first.regs.rdi = s.regs.rdi ∧ first.regs.rsi = s.regs.rdi + 928 ∧
    first.regs.rdx = frame s + 8 ∧ first.regs.rcx = frame s ∧ first.regs.r8 = s.regs.rdx ∧
    (Quic.Handle.X86_64.input first).stride = 352

def Loaded (os : OS) : Prop :=
  ∀ outer inner s, Entry os outer inner s →
    outer.actualCall + outer.displacement = outer.actualEntry ∧
    inner.actualCall + inner.displacement = inner.actualEntry ∧
    outer.actualEntry + BitVec.ofNat 64 (Linked.calleeCall os.profile) +
      Linked.branchDelta os.profile (Linked.nestedBytes os.profile) = inner.actualEntry

def Execution (os : OS) : Prop :=
  (∀ outer inner s, Entry os outer inner s →
    ∃ t, Invocation os outer inner s (CallTrace os outer inner s) t) ∧
  All os (fun _ _ _ es _ => es.length = 25)

def Requirements (os : OS) : Quic.Baseline.Requirements where
  image := Linked.image os.profile
  referenceStatus := All os fun _ _ s _ t =>
    t.regs.rax = (Quic.StreamHandle.run (outerInput s).table (outerInput s).slot (outerInput s).generation).1
  sufficientCapacity := All os fun _ _ _ _ t => t.regs.rax ≠ 1
  referenceOutput := All os fun _ _ s _ t => Output s t
  priorContentsIndependent := All os fun _ _ s _ t => ∀ input, outerInput s = input →
    ∀ i < 8, t.mem.read (addNat s.regs.rdx i) =
      ((Quic.StreamHandle.result input.table input.slot input.generation >>> (8 * i))).setWidth 8
  rollback := All os fun _ _ s _ t => t.regs.rax ≠ 0 → t.mem = s.mem
  commitPropagation := All os fun _ _ s _ t => t.regs.rax = 0 ∧ Output s t ∧ Effects s t
  memoryBounds := ∀ outer inner s es t (e : Entry os outer inner s),
    Invocation os outer inner s es t → MappedEvents e es ∧ Effects s t
  resourceOwnership := Interaction os
  lifetime := Execution os ∧ Interaction os
  noBorrowedPendingAccess := Interaction os
  cancellationSafety := Interaction os
  noDoubleRelease := Interaction os
  transferredObligations := Interaction os
  calleePreconditions := CalleeCondition os
  callingConvention := Loaded os ∧ All os (fun outer _ s _ t => Abi outer s t)
  concurrency := Interaction os
  memoryOrdering := Interaction os
  terminationAndBounds := Execution os
  progressAssumptions := Execution os ∧ CalleeCondition os
  confidentialityClassification := SamePublic os
  publicControlAndAddresses := (All os fun outer inner s es _ => es = CallTrace os outer inner s) ∧ SamePublic os
  callerConfidentialityObligations := SamePublic os
  timingModel := Timing os
  permittedDisclosure := All os fun _ _ s _ t => t.regs.rax = 0 ∧ Output s t ∧ Effects s t
  otherTimingClaims := Timing os
  interactionReference := Interaction os
  effectPaths := Interaction os
  queuedOwnership := Interaction os
  integrationClaims := Loaded os ∧ CalleeCondition os

def LinuxExpected : Prop := Equal (Requirements .linux)
def WindowsExpected : Prop := Equal (Requirements .windows)
def MacosExpected : Prop := Equal (Requirements .macos)

end Quic.StreamHandle.X86_64
