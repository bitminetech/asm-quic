import Arm64.Trusted.ISA.Semantics
import Requirements.QuicShellSockaddr

namespace Quic.ShellSockaddr.ARM64

open Arm64

def words : OS → List (BitVec 32)
  | .linux =>
      [0xa9007c3f, 0xa9017c3f, 0xf9400406, 0x5ac004c6, 0x79000426, 0xf9400003, 0xf100187f,
       0x54000120, 0x52800044, 0x79000024, 0xb9401004, 0xb9000424, 0xd2800204, 0xf9000044,
       0xaa1f03e0, 0xd65f03c0, 0x52800144, 0x79000024, 0xf9400804, 0xf9400c05, 0xf9000424,
       0xf9000825, 0xd2800384, 0xf9000044, 0xaa1f03e0, 0xd65f03c0]
  | .macos =>
      [0xa9007c3f, 0xa9017c3f, 0xf9400406, 0x5ac004c6, 0x79000426, 0xf9400003, 0xf100187f,
       0x54000160, 0x52800204, 0x39000024, 0x52800044, 0x39000424, 0xb9401004, 0xb9000424,
       0xd2800204, 0xf9000044, 0xaa1f03e0, 0xd65f03c0, 0x52800384, 0x39000024, 0x528003c4,
       0x39000424, 0xf9400804, 0xf9400c05, 0xf9000424, 0xf9000825, 0xd2800384, 0xf9000044,
       0xaa1f03e0, 0xd65f03c0]
  | .windows =>
      [0xa9007c3f, 0xa9017c3f, 0xf9400406, 0x5ac004c6, 0x79000426, 0xf9400003, 0xf100187f,
       0x54000120, 0x52800044, 0x79000024, 0xb9401004, 0xb9000424, 0xd2800204, 0xf9000044,
       0xaa1f03e0, 0xd65f03c0, 0x528002e4, 0x79000024, 0xf9400804, 0xf9400c05, 0xf9000424,
       0xf9000825, 0xd2800384, 0xf9000044, 0xaa1f03e0, 0xd65f03c0]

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

def buffers (s : State) : Buffers := ⟨s.readReg64 .x0, s.readReg64 .x1, s.readReg64 .x2⟩

structure Entry (os : OS) (base : Address) (family : Family) (s : State) : Prop where
  extents : EntryBuffers (buffers s) base (4 * (words os).length)
  image : image os base s.mem
  pc : s.pc = base
  running : s.status = .Running
  family : s.mem.read64 (buffers s).input = BitVec.ofNat 64 family.portableCode
  port : s.mem.read64 ((buffers s).input+8) =
    (portAt s.mem.read8 (buffers s).input).zeroExtend 64
  stack : s.sp.toNat % 16 = 0
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  codeExtent : base.toNat + 4 * (words os).length ≤ 2^64
  readInput : ∀ off n, off + n ≤ 32 →
    s.mem.canRead ((buffers s).input + BitVec.ofNat 64 off) n = true
  writeOutput : ∀ off n, off + n ≤ 32 →
    s.mem.canWrite ((buffers s).output + BitVec.ofNat 64 off) n = true
  writeLength : s.mem.canWrite (buffers s).length 8 = true

def expectedTrace (os : OS) (base : Address) (family : Family) (b : Buffers) : List TraceEvent :=
  let event (offset : Nat) (r w : Option (Address × Nat)) : TraceEvent := (base + BitVec.ofNat 64 offset, r, w)
  let pure (offset : Nat) := event offset none none
  let read (offset : Nat) (ptr : Address) (n : Nat) := event offset (some (ptr, n)) none
  let write (offset : Nat) (ptr : Address) (n : Nat) := event offset none (some (ptr, n))
  [write 0 b.output 16, write 4 (b.output+16) 16, read 8 (b.input+8) 8, pure 12,
   write 16 (b.output+2) 2, read 20 b.input 8, pure 24, pure 28] ++
  (match os, family with
   | .macos, .ipv4 =>
     [pure 32, write 36 b.output 1, pure 40, write 44 (b.output+1) 1,
      read 48 (b.input+16) 4, write 52 (b.output+4) 4, pure 56, write 60 b.length 8,
      pure 64, pure 68]
   | .macos, .ipv6 =>
     [pure 72, write 76 b.output 1, pure 80, write 84 (b.output+1) 1,
      read 88 (b.input+16) 8, read 92 (b.input+24) 8, write 96 (b.output+8) 8,
      write 100 (b.output+16) 8, pure 104, write 108 b.length 8, pure 112, pure 116]
   | _, .ipv4 =>
     [pure 32, write 36 b.output 2, read 40 (b.input+16) 4, write 44 (b.output+4) 4,
      pure 48, write 52 b.length 8, pure 56, pure 60]
   | _, .ipv6 =>
     [pure 64, write 68 b.output 2, read 72 (b.input+16) 8, read 76 (b.input+24) 8,
      write 80 (b.output+8) 8, write 84 (b.output+16) 8, pure 88,
      write 92 b.length 8, pure 96, pure 100])

def ambient (s : State) : State :=
  { s with regs := RegFile.empty, pc := 0, mem := Memory.empty, status := .Running, pstate := PState.zero }

def NormalReturn (s t : State) : Prop :=
  t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = .Running ∧
  t.readReg64 .x0 = status ∧
  (∀ r : BitVec 5, r ≠ 0 → r ≠ 3 → r ≠ 4 → r ≠ 5 → r ≠ 6 → t.regs.read r = s.regs.read r) ∧
  ambient t = ambient s

def Expected : Prop := ∀ os base family s, Entry os base family s →
  ∃ t, Fetched (program os base) s (expectedTrace os base family (buffers s)) t ∧
    ByteResult os family (buffers s) s.mem.read8 t.mem.read8 ∧ NormalReturn s t

end Quic.ShellSockaddr.ARM64
