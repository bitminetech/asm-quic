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

end Quic.StreamHandle.X86_64
