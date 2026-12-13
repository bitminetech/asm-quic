import Arm64.Trusted.ISA.Semantics
import Expected.QuicStreamReadContract

namespace Quic.StreamRead.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Profile Load)

inductive OS where | linux | macos | windows

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .macos => .macosArm
  | .windows => .windowsArm

abbrev g (n : BitVec 5) : Reg := .gpr n
abbrev reg (s : Arm64.State) (n : BitVec 5) : Word := s.readReg64 (g n)

def words : List (BitVec 32) :=
  [0xf9400865, 0xf9400469, 0xeb050129, 0x54000763, 0xf9400446,
   0xeb06013f, 0x54000703, 0xb4000726, 0x8b050084, 0xf9400045,
   0xf9400063, 0xf9403009, 0xd37efd2a, 0xb50005ea, 0xeb050129,
   0x540005a3, 0xeb06013f, 0x54000563, 0xf9402c0a, 0xeb0a00a5,
   0x54000503, 0x8b050129, 0xeb09007f, 0x540004a3, 0xf1004063,
   0x54000463, 0xf9402407, 0xaa0903e0, 0xb40003e7, 0xf24008ff,
   0x540003c1, 0xeb070069, 0x54000383, 0x8b07002a, 0xf9400542,
   0xb4000322, 0xeb02013f, 0x540002e3, 0xeb020000, 0x540002a3,
   0xf9400147, 0xeb0200bf, 0x540001e2, 0xb4fffe26, 0x9100414a,
   0x8b05014a, 0xcb050042, 0x39400149, 0x39000089, 0x9100054a,
   0x91000484, 0xf10004c6, 0x54000060, 0xf1000442, 0x54ffff21,
   0xaa1f03e5, 0x17ffffe4, 0xcb0200a5, 0x17ffffe2, 0xb40000a0,
   0xd2800040, 0xd65f03c0, 0xd2800020, 0xd65f03c0, 0xd2800000,
   0xd65f03c0]

def program (base : Word) : Program := Program.ofWords base words

def site (base : Word) (i : Nat) : Word := address base (4 * i)

def Image (base : Word) (mem : Memory) : Prop :=
  ∀ i : Fin words.length,
    let a := site base i
    a.toNat % 4 = 0 ∧ mem.canExec a 4 = true ∧ mem.read32 a = words[i.val]

structure State where
  cpu : Arm64.State
  arenaExtent : Nat
  dstExtent : Nat
  publicHeader : Nat → Prop
  payloadLoan : Nat → Prop
  outside : List (Region × Bool)

def observe (i : Instr) (s : Arm64.State) : Access :=
  match i with
  | .ldr _ w _ _ a => ⟨s.pc, 4, some ((evalAddrMode s a).1,w.bytes), none⟩
  | .str w _ a => ⟨s.pc, 4, none, some ((evalAddrMode s a).1,w.bytes)⟩
  | _ => ⟨s.pc, 4, none, none⟩

/-- All instructions are fetched and decoded from the current machine memory. -/
inductive Steps (base resume : Word) : Arm64.State → List Access → Arm64.State → Prop where
  | returned (s : Arm64.State) : s.pc = resume → s.status = .Running → Steps base resume s [] s
  | step {s t : Arm64.State} {i : Instr} {rest : List Access} :
      s.pc ≠ resume → s.status = .Running →
      (program base).fetchMem s.mem s.pc = some i →
      Steps base resume ((program base).evalInst i s) rest t →
      Steps base resume s (observe i s :: rest) t

def key {p : Profile} (l : Load p) (s : State) : Public :=
  let r := reg s.cpu
  keyOf l s.cpu.sp (r 0) (r 1) (r 2) (r 3) (r 4) s.cpu.mem.read64

structure Loaded (os : OS) (l : Load os.profile) (s : State) : Prop where
  linkEntry : l.linkedEntry = linkedEntry os.profile
  linkCall : l.linkedCall = linkedCall os.profile
  pc : s.cpu.pc = l.actualEntry
  live : s.cpu.status = .Running
  link : reg s.cpu 30 = continuation l
  stackAlign : s.cpu.sp.toNat % 16 = 0
  geometry : Geometry os.profile (key l s)
  borrowed : Borrowed os.profile (key l s) s.outside
  arenaExtent : (key l s).values.arenaExtent = s.arenaExtent
  dstExtent : (key l s).values.destinationExtent = s.dstExtent
  provenance : Provenance (key l s) s.cpu.mem.read64 s.publicHeader s.payloadLoan
  image : Image l.actualEntry s.cpu.mem
  returnExec : s.cpu.mem.canExec (continuation l) 4 = true
  returnAlign : (continuation l).toNat % 4 = 0
  read : ∀ r ∈ dataLoans os.profile (key l s), ∀ a w,
    (w = 8 ∨ w = 1) → Within r a w → s.cpu.mem.canRead a w = true
  write : ∀ a, (destinationRegion (key l s)).Contains a → s.cpu.mem.canWrite a 1 = true

def frame (s t : State) : Prop :=
  (∀ r : BitVec 5, 10 < r.toNat → t.cpu.regs.read r = s.cpu.regs.read r) ∧
  {t.cpu with regs := s.cpu.regs, pc := s.cpu.pc, pstate := s.cpu.pstate, mem := s.cpu.mem} = s.cpu ∧
  t.cpu.mem.perm = s.cpu.mem.perm ∧ {t with cpu := s.cpu} = s

def machine (os : OS) : Model os.profile where
  State := State
  image := (words.flatMap Program.wordToBytesLE).map UInt8.ofBitVec
  entry := Loaded os
  key := key
  outside := State.outside
  publicHeader := State.publicHeader
  payloadLoan := State.payloadLoan
  run := fun l s es t => Steps l.actualEntry (continuation l) s.cpu es t.cpu ∧
    {t with cpu := s.cpu} = s
  byte := (·.cpu.mem.read8)
  word := (·.cpu.mem.read64)
  status := (reg ·.cpu 0)
  abi := fun l s t => t.cpu.pc = continuation l ∧ t.cpu.status = .Running ∧
    t.cpu.sp = s.cpu.sp ∧ frame s t
  frame := frame
  ordinary := fun base e => e.width = 4 ∧ ∃ i < words.length, e.pc = site base i

def LinuxExpected : Prop := Baseline.Equal (requirements (machine .linux))
def MacosExpected : Prop := Baseline.Equal (requirements (machine .macos))
def WindowsExpected : Prop := Baseline.Equal (requirements (machine .windows))

end Quic.StreamRead.ARM64
