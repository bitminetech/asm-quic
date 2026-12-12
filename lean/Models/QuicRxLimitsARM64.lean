import Arm64.Trusted.ISA.Semantics
import Expected.QuicRxLimitsBaseline

namespace Quic.RxLimits.ARM64

open Arm64 Baseline
open Quic.Put24.Contract (Profile Load)

def words : List (BitVec 32) :=
  [0xf9400044, 0xd2e80005, 0xeb05009f, 0x540003e2, 0xf9400445,
  0xf940a406, 0xeb06009f, 0x540003a8, 0xf940a007, 0xb40000e5,
  0xb10004df, 0x54000060, 0xeb06009f, 0x540002e1, 0xeb07009f,
  0x540002a3, 0xf940a808, 0xeb08009f, 0x54000208, 0xeb07009f,
  0x54000149, 0xcb070087, 0xf9442c28, 0xab0800e7, 0x54000142,
  0xf9442828, 0xeb0800ff, 0x540000e8, 0xf900a004, 0xf9042c27,
  0xd2800007, 0xb40000c5, 0xf900a404, 0x14000004, 0xd2800067,
  0x14000002, 0xd28000c7, 0xf9000067, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x4 (.Offset .x2 0),
   .moveWide .W64 .MOVZ .x5 16384 48,
   .addSubShift .W64 .SUBS .xzr .x4 .x5 .LSL 0, .bCond .CS 124,
   .ldr .W64 .X64 false .x5 (.Offset .x2 8),
   .ldr .W64 .X64 false .x6 (.Offset .x0 328),
   .addSubShift .W64 .SUBS .xzr .x4 .x6 .LSL 0, .bCond .HI 116,
   .ldr .W64 .X64 false .x7 (.Offset .x0 320), .cbz .W64 false .x5 28,
   .addSubImm .W64 .ADDS .xzr .x6 1 false, .bCond .EQ 12,
   .addSubShift .W64 .SUBS .xzr .x4 .x6 .LSL 0, .bCond .NE 92,
   .addSubShift .W64 .SUBS .xzr .x4 .x7 .LSL 0, .bCond .CC 84,
   .ldr .W64 .X64 false .x8 (.Offset .x0 336),
   .addSubShift .W64 .SUBS .xzr .x4 .x8 .LSL 0, .bCond .HI 64,
   .addSubShift .W64 .SUBS .xzr .x4 .x7 .LSL 0, .bCond .LS 40,
   .addSubShift .W64 .SUB .x7 .x4 .x7 .LSL 0,
   .ldr .W64 .X64 false .x8 (.Offset .x1 2136),
   .addSubShift .W64 .ADDS .x7 .x7 .x8 .LSL 0, .bCond .CS 40,
   .ldr .W64 .X64 false .x8 (.Offset .x1 2128),
   .addSubShift .W64 .SUBS .xzr .x7 .x8 .LSL 0, .bCond .HI 28,
   .str .X64 .x4 (.Offset .x0 320), .str .X64 .x7 (.Offset .x1 2136),
   .moveWide .W64 .MOVZ .x7 0 0, .cbz .W64 false .x5 24,
   .str .X64 .x4 (.Offset .x0 328), .b 16,
   .moveWide .W64 .MOVZ .x7 3 0, .b 8,
   .moveWide .W64 .MOVZ .x7 6 0, .str .X64 .x7 (.Offset .x3 0),
   .moveWide .W64 .MOVZ .x0 0 0, .ret .lr]

def image : List UInt8 :=
  (words.flatMap Program.wordToBytesLE).map UInt8.ofBitVec

def program (base : Address) : Program := Program.ofWords base words [] noSyscalls

def site (base : Address) (i : Nat) : Address := address base (4*i)

def HasImage (base : Address) (m : Memory) : Prop :=
  ∀ i : Fin words.length,
    let pc := site base i.val
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = words[i.val]

def observation (inst : Instr) (s : State) : Access :=
  match inst with
  | .ldr _ size _ _ mode => ⟨s.pc, 4, some ((evalAddrMode s mode).1, size.bytes), none⟩
  | .str size _ mode => ⟨s.pc, 4, none, some ((evalAddrMode s mode).1, size.bytes)⟩
  | _ => ⟨s.pc, 4, none, none⟩

/-- A step fetches the next word from live executable memory. -/
inductive Executes (base stop : Address) : List Access → State → State → Prop where
  | done (s : State) (ret : s.pc = stop) : Executes base stop [] s s
  | step {es : List Access} {s t : State} {inst : Instr}
      (live : s.status = .Running) (notReturned : s.pc ≠ stop)
      (fetch : (program base).fetchMem s.mem s.pc = some inst)
      (tail : Executes base stop es ((program base).evalInst inst s) t) :
      Executes base stop (observation inst s :: es) s t

inductive OS where | linux | macos | windows

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .macos => .macosArm
  | .windows => .windowsArm

def buffers (s : State) : Buffers :=
  ⟨s.readReg64 .x0, s.readReg64 .x1, s.readReg64 .x2, s.readReg64 .x3⟩

def publicKey {os : OS} (l : Load os.profile) (s : State) : Public :=
  ⟨l.actualEntry, returnPC l, s.sp, buffers s,
    readState s.mem.read64 (buffers s), readRequest s.mem.read64 (buffers s)⟩

structure Loaded (os : OS) (l : Load os.profile) (s : State) : Prop where
  identity : l.linkedEntry = linkedEntry os.profile ∧ l.linkedCall ∈ linkedCalls os.profile
  geometry : Geometry os.profile (publicKey (os := os) l s)
  pc : s.pc = l.actualEntry
  running : s.status = .Running
  image : HasImage l.actualEntry s.mem
  streamRead : ∀ off ∈ [320, 328, 336], s.mem.canRead (address (buffers s).stream off) 8 = true
  connectionRead : ∀ off ∈ [2128, 2136], s.mem.canRead (address (buffers s).connection off) 8 = true
  requestRead : ∀ off ∈ [0, 8], s.mem.canRead (address (buffers s).request off) 8 = true
  streamWrite : ∀ off ∈ [320, 328], s.mem.canWrite (address (buffers s).stream off) 8 = true
  connectionWrite : s.mem.canWrite (address (buffers s).connection 2136) 8 = true
  outputWrite : s.mem.canWrite (buffers s).output 8 = true
  stackAligned : s.sp.toNat % 16 = 0
  link : s.readReg64 .lr = returnPC l
  linkExecutable : s.mem.canExec (returnPC l) 4 = true
  returnOutside : ¬ (codeRegion os.profile (publicKey (os := os) l s)).Contains (returnPC l)

def preserved (s t : State) : Prop :=
  (∀ i : BitVec 5, i ≠ 0 → i ≠ 4 → i ≠ 5 → i ≠ 6 → i ≠ 7 → i ≠ 8 →
    t.regs.read i = s.regs.read i) ∧
  { t with regs := s.regs, mem := s.mem, pstate := s.pstate, pc := s.pc } = s

def registered (os : OS) : Model os.profile where
  State := State
  image := image
  entry := Loaded os
  key := fun l => publicKey (os := os) l
  run := fun l => fun s es t => Executes l.actualEntry (returnPC l) es s t
  byte := fun s => s.mem.read8
  word := fun s => s.mem.read64
  status := fun s => s.readReg64 .x0
  abi := fun l s t => t.pc = returnPC l ∧ t.status = .Running ∧ preserved s t
  permissions := fun s t => ∀ a, t.mem.perm a = s.mem.perm a
  effects := fun s t => t.trace = s.trace

end Quic.RxLimits.ARM64
