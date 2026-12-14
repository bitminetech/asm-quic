import Arm64.Trusted.ISA.Semantics
import Expected.QuicShellInitContract

namespace Quic.ShellInit.ARM64

open Quic.ShellSockaddr (Address TraceEvent Within Span Apart OS)
open Quic.Put24.Contract (Profile Load)
open Quic.ShellInit.Registered

open Arm64 hiding TraceEvent

def profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

def words (_os : OS) : List (BitVec 32) :=
  [0xa9ba7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xa9046bf9,
   0xa90573fb, 0xf9400009, 0xd280160a, 0xeb0a013f, 0xaa0003e1, 0xd2800020,
   0x54000063, 0xf900043f, 0xd2800000, 0xa94573fb, 0xa9446bf9, 0xa94363f7,
   0xa9425bf5, 0xa94153f3, 0xa8c67bfd, 0xd65f03c0]

def serialized (os : OS) : List UInt8 :=
  (words os).flatMap fun w => (List.range 4).map fun i =>
    UInt8.ofBitVec (w.extractLsb' (8*i) 8)

def program (os : OS) (base : Address) : Program := Program.ofWords base (words os)

def image (os : OS) (base : Address) (m : Memory) : Prop :=
  ∀ i : Fin (words os).length,
    let p := base + BitVec.ofNat 64 (4*i.val)
    p.toNat % 4 = 0 ∧ m.canExec p 4 = true ∧ m.read32 p = (words os)[i.val]

def observe (s : State) (i : Instr) : TraceEvent :=
  (s.pc,
    match i with
    | .ldp .W64 _ _ _ (.Offset r off) => some (s.readReg64 r + off, 16)
    | .ldp .W64 _ _ _ (.PostIndex r _) => some (s.readReg64 r, 16)
    | .ldr _ width _ _ (.Offset r off) => some (s.readReg64 r + off, width.bytes)
    | _ => none,
    match i with
    | .str width _ (.Offset r off) => some (s.readReg64 r + off, width.bytes)
    | .stp .W64 _ _ (.PreIndex r off) => some (s.readReg64 r + off, 16)
    | .stp .W64 _ _ (.Offset r off) => some (s.readReg64 r + off, 16)
    | _ => none)

inductive Fetched (prog : Program) : State → List TraceEvent → State → Prop where
  | done (s : State) : Fetched prog s [] s
  | next {s t : State} {i : Instr} {trace : List TraceEvent}
      (running : s.status = .Running)
      (fetch : prog.fetchMem s.mem s.pc = some i)
      (remaining : Fetched prog (prog.evalInst i s) trace t) :
      Fetched prog s (observe s i :: trace) t

structure Entry (os : OS) (base : Address) (extent : Nat) (s : State) : Prop where
  geometry : Region (s.readReg64 .x0) extent base (4 * (words os).length) (s.sp - 96) 96
  space : 96 ≤ s.sp.toNat
  size : (s.mem.read64 (s.readReg64 .x0)).toNat = extent
  image : image os base s.mem
  pc : s.pc = base
  running : s.status = .Running
  stack : s.sp.toNat % 16 = 0
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  codeExtent : base.toNat + 4 * (words os).length ≤ 2^64
  readSize : s.mem.canRead (s.readReg64 .x0) 8 = true
  writeCount : required ≤ extent → s.mem.canWrite (s.readReg64 .x0 + 8) 8 = true
  stackRead : ∀ i n, i + n ≤ 96 → s.mem.canRead (s.sp - 96 + BitVec.ofNat 64 i) n = true
  stackWrite : ∀ i n, i + n ≤ 96 → s.mem.canWrite (s.sp - 96 + BitVec.ofNat 64 i) n = true

def ambient (s : State) : State :=
  { s with regs := RegFile.empty, pc := 0, mem := Memory.empty, status := .Running, pstate := PState.zero }

def NormalReturn (s t : State) : Prop :=
  t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = .Running ∧
  (∀ r : BitVec 5, r ≠ 0 → r ≠ 1 → r ≠ 9 → r ≠ 10 → t.regs.read r = s.regs.read r) ∧
  ambient t = ambient s ∧ t.mem.perm = s.mem.perm

def plan (short : Bool) : List Site :=
  [⟨0, 4, .saved true 0 16⟩, ⟨4, 4, .none⟩, ⟨8, 4, .saved true 16 16⟩,
   ⟨12, 4, .saved true 32 16⟩, ⟨16, 4, .saved true 48 16⟩, ⟨20, 4, .saved true 64 16⟩,
   ⟨24, 4, .saved true 80 16⟩, ⟨28, 4, .header⟩, ⟨32, 4, .none⟩,
   ⟨36, 4, .none⟩, ⟨40, 4, .none⟩, ⟨44, 4, .none⟩,
   ⟨48, 4, .none⟩] ++
  (if short then [] else [⟨52, 4, .count⟩, ⟨56, 4, .none⟩]) ++
  [⟨60, 4, .saved false 80 16⟩, ⟨64, 4, .saved false 64 16⟩, ⟨68, 4, .saved false 48 16⟩,
   ⟨72, 4, .saved false 32 16⟩, ⟨76, 4, .saved false 16 16⟩, ⟨80, 4, .saved false 0 16⟩,
   ⟨84, 4, .none⟩]


end Quic.ShellInit.ARM64
