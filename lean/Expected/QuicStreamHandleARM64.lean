import Expected.QuicStreamHandleImages
import Expected.QuicHandleARM64

namespace Quic.StreamHandle.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract

def words : List (BitVec 32) :=
  [0xa9be7bfd, 0x910003fd, 0xcb000029, 0xf9000be9, 0xd2802c09, 0xf9000fe9,
   0xaa0203e4, 0x910e8001, 0x910063e2, 0x910043e3, 0x97ffffc6, 0xa8c27bfd, 0xd65f03c0]

def program (base : Address) : Program := .ofWords base words

def atOffset (base : Address) (off : Nat) : Address := base + BitVec.ofNat 64 off

def frame (s : State) : Address := s.sp - 32#64

def argument (s : State) (index : BitVec 5) : Address := s.readReg64 (.gpr index)

def saves (s : State) : List (Address × Address) :=
  [(frame s, argument s 29), (frame s + 8, argument s 30),
   (frame s + 16, argument s 1 - argument s 0), (frame s + 24, 352)]

def savedMemory (s : State) : Memory :=
  (saves s).foldl (fun m (address, value) => m.write64 address value) s.mem

def HasImage (base : Address) (m : Memory) : Prop :=
  ∀ i : Fin words.length,
    let a := atOffset base (4 * i.val)
    a.toNat % 4 = 0 ∧ m.canExec a 4 = true ∧ m.read32 a = words[i.val]

def observe (s : State) (i : Instr) : Quic.Handle.Registered.TraceEvent :=
  match i with
  | .stp .W64 _ _ (.PreIndex .sp off) => (s.pc, none, some (s.sp + off, 16))
  | .str .X64 _ (.Offset .sp off) => (s.pc, none, some (s.sp + off, 8))
  | .ldp .W64 _ _ _ (.PostIndex .sp _) => (s.pc, some (s.sp, 16), none)
  | _ => (s.pc, none, none)

inductive Fetched (prog : Program) : State → List Quic.Handle.Registered.TraceEvent → State → Prop where
  | done (s : State) : Fetched prog s [] s
  | next {s u : State} {i : Instr} {events : List Quic.Handle.Registered.TraceEvent}
      (running : s.status = .Running)
      (fetch : prog.fetchMem s.mem s.pc = some i)
      (remaining : Fetched prog (prog.evalInst i s) events u) :
      Fetched prog s (observe s i :: events) u

def setupTrace (base : Address) (s : State) : List Quic.Handle.Registered.TraceEvent :=
  [(base, none, some (frame s, 16)), (base + 4, none, none), (base + 8, none, none),
   (base + 12, none, some (frame s + 16, 8)), (base + 16, none, none),
   (base + 20, none, some (frame s + 24, 8)), (base + 24, none, none),
   (base + 28, none, none), (base + 32, none, none), (base + 36, none, none),
   (base + 40, none, none)]

structure SetupEntry (base : Address) (s : State) : Prop where
  pc : s.pc = base
  running : s.status = .Running
  code : HasImage base s.mem
  alignment : s.sp.toNat % 16 = 0
  stackWritable : ∀ i : Fin 4, s.mem.canWrite (atOffset (frame s) (8 * i.val)) 8 = true
  stackCodeApart : ∀ i < 52, ∀ j < 32,
    atOffset base i ≠ atOffset (frame s) j

def SetupExpected : Prop :=
  ∀ base s, SetupEntry base s → ∃ t,
    Fetched (program base) s (setupTrace base s) t ∧
    t.status = .Running ∧ t.sp = frame s ∧ t.pc = base + 40 + (-232#64) ∧ t.mem = savedMemory s ∧
    argument t 0 = argument s 0 ∧ argument t 1 = argument s 0 + 928 ∧
    argument t 2 = frame s + 24 ∧ argument t 3 = frame s + 16 ∧
    argument t 4 = argument s 2 ∧ argument t 29 = frame s ∧ argument t 30 = base + 44 ∧
    Quic.Handle.ARM64.ambient t = {Quic.Handle.ARM64.ambient s with sp := frame s} ∧
    ∀ i : BitVec 5, i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 9 → i ≠ 29 → i ≠ 30 →
      t.regs.read i = s.regs.read i

def finishTrace (base : Address) (s : State) : List Quic.Handle.Registered.TraceEvent :=
  [(base + 44, some (s.sp, 16), none), (base + 48, none, none)]

structure FinishEntry (base : Address) (s : State) : Prop where
  pc : s.pc = base + 44
  running : s.status = .Running
  code : HasImage base s.mem
  alignment : s.spAligned = true
  lowReadable : s.mem.canRead s.sp 8 = true
  highReadable : s.mem.canRead (s.sp + 8) 8 = true

def FinishExpected : Prop :=
  ∀ base s, FinishEntry base s → ∃ t,
    Fetched (program base) s (finishTrace base s) t ∧
    t.status = .Running ∧ t.sp = s.sp + 32 ∧ t.pc = s.mem.read64 (s.sp + 8) ∧
    t.mem = s.mem ∧ argument t 29 = s.mem.read64 s.sp ∧
    argument t 30 = s.mem.read64 (s.sp + 8) ∧
    Quic.Handle.ARM64.ambient t = {Quic.Handle.ARM64.ambient s with sp := s.sp + 32} ∧
    ∀ i : BitVec 5, i ≠ 29 → i ≠ 30 → t.regs.read i = s.regs.read i

end Quic.StreamHandle.ARM64
