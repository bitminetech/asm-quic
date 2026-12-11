import Expected.QuicStreamHandleARM64
import Reference.QuicStreamHandle

namespace Quic.StreamHandle.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract
open Quic.Handle.Registered (StateLayout Input)
def apart (a : Address) (an : Nat) (b : Address) (bn : Nat) : Prop :=
  ∀ i < an, ∀ j < bn, atOffset a i ≠ atOffset b j

abbrev OS := Quic.Handle.ARM64.OS

def outerInput (s : State) : Input :=
  ⟨s.mem.read64 (argument s 0 + 928), 352, argument s 1 - argument s 0, s.mem.read32 (argument s 1)⟩

structure Entry (os : OS) (outer inner : Load os.profile) (s : State)
    extends SetupEntry outer.actualEntry s where
  caller : Linked.Mounted os.profile outer s.mem.read8 (fun a n => s.mem.canExec a n = true)
  nestedEntry : inner.linkedEntry = Linked.calleeEntry os.profile
  nestedCall : inner.linkedCall = Linked.entry os.profile + BitVec.ofNat 64 (Linked.calleeCall os.profile)
  nestedSlide : inner.slide = outer.slide
  nestedActualEntry : inner.actualEntry = outer.actualEntry - 192
  nestedActualCall : inner.actualCall = outer.actualEntry + 40
  nestedCode : Quic.Handle.ARM64.HasImage inner.actualEntry s.mem
  layout : StateLayout (outerInput s) (argument s 0) (argument s 0 + 928) (argument s 2)
  returnAddress : argument s 30 = outer.actualCall + 4
  stackLimit : 32 ≤ s.sp.toNat
  stackExtent : (Region.mk (frame s) 32).Valid
  tableAligned : (argument s 0 + 928).toNat % 8 = 0
  streamAligned : (argument s 1).toNat % 8 = 0
  outputAligned : (argument s 2).toNat % 8 = 0
  tableExtent : (Region.mk (argument s 0 + 928) 8).Valid
  streamExtent : (Region.mk (argument s 1) 4).Valid
  outputExtent : (Region.mk (argument s 2) 8).Valid
  codeExtent : (Region.mk outer.actualEntry 52).Valid
  nestedExtent : (Region.mk inner.actualEntry 80).Valid
  tableReadable : s.mem.canRead (argument s 0 + 928) 8 = true
  streamReadable : s.mem.canRead (argument s 1) 4 = true
  outputWritable : s.mem.canWrite (argument s 2) 8 = true
  stackReadable : ∀ i : Fin 4, s.mem.canRead (atOffset (frame s) (8*i.val)) 8 = true
  stackTable : apart (argument s 0 + 928) 8 (frame s) 32
  stackStream : apart (argument s 1) 4 (frame s) 32
  stackCallee : apart inner.actualEntry 80 (frame s) 32
  outputTable : (Region.mk (argument s 2) 8).Disjoint ⟨argument s 0 + 928,8⟩
  outputStack : (Region.mk (argument s 2) 8).Disjoint ⟨frame s,32⟩
  outputStackBytes : apart (frame s) 32 (argument s 2) 8
  outputWrapper : apart outer.actualEntry 52 (argument s 2) 8
  outputCallee : apart inner.actualEntry 80 (argument s 2) 8

def CallTrace (os : OS) (outer inner : Load os.profile) (s : State) : List Quic.Handle.Registered.TraceEvent :=
  setupTrace outer.actualEntry s ++ Quic.Handle.Registered.trace os.profile
    ⟨inner.actualEntry, argument s 0 + 928, frame s + 24#64, frame s + 16#64, argument s 1,
      argument s 2, frame s, outer.actualEntry + 44, true⟩ ++
    [(outer.actualEntry + 44, some (frame s,16), none), (outer.actualEntry + 48, none, none)]

def Invocation (os : OS) (outer inner : Load os.profile) (s : State)
    (events : List Quic.Handle.Registered.TraceEvent) (final : State) : Prop :=
  ∃ headEvents middle suffix first last,
    headEvents.length = 11 ∧ suffix.length = 2 ∧
    Fetched (program outer.actualEntry) s headEvents first ∧
    (Quic.Handle.ARM64.registered os).fetched inner first middle last ∧
    Fetched (program outer.actualEntry) last suffix final ∧ events = headEvents ++ middle ++ suffix

def expectedResult (s : State) : Address :=
  let i := outerInput s
  Quic.StreamHandle.result i.table i.slot i.generation

def Correct (os : OS) (outer inner : Load os.profile) (s : State) (events : List Quic.Handle.Registered.TraceEvent)
    (t : State) : Prop :=
  events = CallTrace os outer inner s ∧ t.status = .Running ∧
  argument t 0 = 0 ∧ t.pc = outer.actualCall + 4 ∧ t.sp = s.sp ∧
  t.mem = (savedMemory s).write64 (argument s 2) (expectedResult s) ∧
  (∀ i : BitVec 5, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 5 →
    i ≠ 6 → i ≠ 7 → i ≠ 8 → i ≠ 9 → t.regs.read i = s.regs.read i) ∧
  (∀ i < 8, t.mem.read8 (atOffset (argument s 2) i) =
    ((expectedResult s) >>> (8 * i)).setWidth 8) ∧
  (∀ a, (∀ i < 32, a ≠ atOffset (frame s) i) → (∀ i < 8, a ≠ atOffset (argument s 2) i) →
    t.mem.read8 a = s.mem.read8 a)

def CompleteExpected (os : OS) : Prop :=
  ∀ outer inner s, Entry os outer inner s →
    (∃ t, Invocation os outer inner s (CallTrace os outer inner s) t) ∧
    ∀ es t, Invocation os outer inner s es t → Correct os outer inner s es t

end Quic.StreamHandle.ARM64
