import Arm64.Trusted.ISA.Semantics
import Reference.QuicShellAddress

namespace Quic.ShellAddress.ARM64

open Quic.ShellSockaddr hiding Buffers EntryBuffers ByteResult

open Arm64 hiding TraceEvent

def words : OS → List (BitVec 32)
  | .linux =>
      [0xa9017c3f, 0x79400402, 0x5ac00442, 0xf9000422, 0x79400003,
       0x7100287f, 0x540000e0, 0xd2800083, 0xf9000023, 0xb9400404,
       0xb9001024, 0xaa1f03e0, 0xd65f03c0, 0xd28000c3, 0xf9000023,
       0xf9400404, 0xf9400805, 0xa9011424, 0xaa1f03e0, 0xd65f03c0]
  | .macos =>
      [0xa9017c3f, 0x79400402, 0x5ac00442, 0xf9000422, 0x39400403,
       0x7100787f, 0x540000e0, 0xd2800083, 0xf9000023, 0xb9400404,
       0xb9001024, 0xaa1f03e0, 0xd65f03c0, 0xd28000c3, 0xf9000023,
       0xf9400404, 0xf9400805, 0xa9011424, 0xaa1f03e0, 0xd65f03c0]
  | .windows =>
      [0xa9017c3f, 0x79400402, 0x5ac00442, 0xf9000422, 0x79400003,
       0x71005c7f, 0x540000e0, 0xd2800083, 0xf9000023, 0xb9400404,
       0xb9001024, 0xaa1f03e0, 0xd65f03c0, 0xd28000c3, 0xf9000023,
       0xf9400404, 0xf9400805, 0xa9011424, 0xaa1f03e0, 0xd65f03c0]

def program (os : OS) (base : Address) : Program := Program.ofWords base (words os)

def image (os : OS) (base : Address) (m : Memory) : Prop :=
  ∀ i : Fin (words os).length,
    let p := base + BitVec.ofNat 64 (4*i.val)
    p.toNat % 4 = 0 ∧ m.canExec p 4 = true ∧ m.read32 p = (words os)[i.val]

def observe (s : State) (i : Instr) : TraceEvent :=
  (s.pc,
    match i with
    | .ldr _ width _ _ (.Offset r off) => some (s.readReg64 r + off, width.bytes)
    | _ => none,
    match i with
    | .str width _ (.Offset r off) => some (s.readReg64 r + off, width.bytes)
    | .stp .W64 _ _ (.Offset r off) => some (s.readReg64 r + off, 16)
    | _ => none)

inductive Fetched (prog : Program) : State → List TraceEvent → State → Prop where
  | done (s : State) : Fetched prog s [] s
  | next {s t : State} {i : Instr} {trace : List TraceEvent}
      (running : s.status = .Running)
      (fetch : prog.fetchMem s.mem s.pc = some i)
      (remaining : Fetched prog (prog.evalInst i s) trace t) :
      Fetched prog s (observe s i :: trace) t

def buffers (s : State) : Buffers := ⟨s.readReg64 .x0, s.readReg64 .x1⟩

structure Entry (os : OS) (base : Address) (family : Family) (s : State) : Prop where
  extents : EntryBuffers family (buffers s) base (4 * (words os).length)
  image : image os base s.mem
  pc : s.pc = base
  running : s.status = .Running
  familyBytes : s.mem.readSized (if os = .macos then .B8 else .H16) false
    ((buffers s).input + BitVec.ofNat 64 (familyOffset os)) = BitVec.ofNat 64 (nativeFamily os family)
  stack : s.sp.toNat % 16 = 0
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  codeExtent : base.toNat + 4 * (words os).length ≤ 2^64
  readInput : ∀ off n, off + n ≤ nativeLength family →
    s.mem.canRead ((buffers s).input + BitVec.ofNat 64 off) n = true
  writeOutput : ∀ off n, off + n ≤ 32 →
    s.mem.canWrite ((buffers s).output + BitVec.ofNat 64 off) n = true

def expectedTrace (os : OS) (base : Address) (family : Family) (b : Buffers) : List TraceEvent :=
  let event (offset : Nat) (r w : Option (Address × Nat)) : TraceEvent := (base + BitVec.ofNat 64 offset, r, w)
  let pure (offset : Nat) := event offset none none
  let read (offset : Nat) (ptr : Address) (n : Nat) := event offset (some (ptr, n)) none
  let write (offset : Nat) (ptr : Address) (n : Nat) := event offset none (some (ptr, n))
  [write 0 (b.output+16) 16, read 4 (b.input+2) 2, pure 8, write 12 (b.output+8) 8,
   read 16 (b.input + BitVec.ofNat 64 (familyOffset os)) (familyWidth os), pure 20, pure 24] ++
  match family with
  | .ipv4 => [pure 28, write 32 b.output 8, read 36 (b.input+4) 4,
              write 40 (b.output+16) 4, pure 44, pure 48]
  | .ipv6 => [pure 52, write 56 b.output 8, read 60 (b.input+8) 8, read 64 (b.input+16) 8,
              write 68 (b.output+16) 16, pure 72, pure 76]

def ambient (s : State) : State :=
  { s with regs := RegFile.empty, pc := 0, mem := Memory.empty, status := .Running, pstate := PState.zero }

def NormalReturn (s t : State) : Prop :=
  t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = .Running ∧
  t.readReg64 .x0 = status ∧
  (∀ r : BitVec 5, r ≠ 0 → r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 2 → t.regs.read r = s.regs.read r) ∧
  ambient t = ambient s

def Expected : Prop := ∀ os base family s, Entry os base family s →
  ∃ t, Fetched (program os base) s (expectedTrace os base family (buffers s)) t ∧
    ByteResult family (buffers s) s.mem.read8 t.mem.read8 ∧ NormalReturn s t

end Quic.ShellAddress.ARM64
