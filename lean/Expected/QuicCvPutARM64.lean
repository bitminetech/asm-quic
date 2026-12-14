import Arm64.Trusted.ISA.Semantics
import Expected.QuicCvPutBaseline

namespace Quic.CvPut.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Profile Load)

inductive OS where | linux | macos | windows

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .macos => .macosArm
  | .windows => .windowsArm

abbrev g (n : BitVec 5) : Reg := .gpr n
abbrev reg (s : Arm64.State) (n : BitVec 5) : Word := s.readReg64 (g n)

def words : List (BitVec 32) := [
    0xf9400043, 0xf102687f, 0x540006c3, 0xd2800303, 0xf9000443, 0xd2801043,
    0xf9000843, 0xd2840403, 0xf2a40403, 0xf2c40403, 0xf2e40403, 0xf9000c43,
    0xf9001043, 0xf9001443, 0xf9001843, 0xf9001c43, 0xf9002043, 0xf9002443,
    0xf9002843, 0xd2898a83, 0xf2a40a63, 0xf2c5c623, 0xf2e58663, 0xf9002c43,
    0xf9400000, 0xb40000c0, 0xd28e6403, 0xf2ae4ca3, 0xf2ccaec3, 0xf2e40e43,
    0x14000005, 0xd28c6403, 0xf2ad2d83, 0xf2cdcca3, 0xf2e40e83, 0xf9003043,
    0xd28ca863, 0xf2ae8e43, 0xf2cccd23, 0xf2ec6d23, 0xf9003443, 0xd28e8c23,
    0xf2aacca3, 0xf2ce4ca3, 0xf2eccd23, 0xf9003843, 0x52800f23, 0x7900f043,
    0x9101e842, 0xd2800404, 0x38401423, 0x38001443, 0xf1000484, 0x54ffffa1,
    0xd2800000, 0xd65f03c0, 0xd2800020, 0xd65f03c0]

def program (base : Word) : Program := Program.ofWords base words

def site (base : Word) (i : Nat) : Word := atOffset base (4 * i)

def Image (base : Word) (mem : Memory) : Prop :=
  ∀ i : Fin words.length,
    let a := site base i
    a.toNat % 4 = 0 ∧ mem.canExec a 4 = true ∧ mem.read32 a = words[i.val]

structure State where
  cpu : Arm64.State
  extent : Nat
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
  ⟨l.actualEntry, continuation l, r 0, r 1, r 2, s.cpu.sp, s.extent,
    (s.cpu.mem.read64 (r 2)).toNat, s.cpu.mem.read64 (r 0) != 0⟩

structure Loaded (os : OS) (l : Load os.profile) (s : State) : Prop where
  linkEntry : l.linkedEntry = linkedEntry os.profile
  linkCall : l.linkedCall ∈ linkedCalls os.profile
  linked : Linked l (key l s) s.cpu.mem.read8 (fun a => s.cpu.mem.canExec a 1 = true)
  pc : s.cpu.pc = l.actualEntry
  live : s.cpu.status = .Running
  link : reg s.cpu 30 = continuation l
  stackAlign : s.cpu.sp.toNat % 16 = 0
  geometry : Geometry os.profile (4 * words.length) (key l s)
  borrowed : Borrowed os.profile (4 * words.length) (key l s) s.outside
  image : Image l.actualEntry s.cpu.mem
  returnExec : s.cpu.mem.canExec (continuation l) 4 = true
  returnAlign : (continuation l).toNat % 4 = 0
  headerRead : s.cpu.mem.canRead (reg s.cpu 2) 8 = true
  roleRead : s.cpu.mem.canRead (reg s.cpu 0) 8 = true
  hashRead : ∀ i < 32, s.cpu.mem.canRead (atOffset (reg s.cpu 1) i) 1 = true
  wordWrite : requiredSize ≤ (key l s).capacity → ∀ i ∈ wordOffsets,
    s.cpu.mem.canWrite (atOffset (reg s.cpu 2) i) 8 = true
  separatorWrite : requiredSize ≤ (key l s).capacity →
    s.cpu.mem.canWrite (atOffset (reg s.cpu 2) 120) 2 = true
  hashWrite : requiredSize ≤ (key l s).capacity → ∀ i < 32,
    s.cpu.mem.canWrite (atOffset (reg s.cpu 2) (122 + i)) 1 = true

def frame (s t : State) : Prop :=
  (∀ r : BitVec 5, 7 < r.toNat → t.cpu.regs.read r = s.cpu.regs.read r) ∧
  {t.cpu with regs := s.cpu.regs, pc := s.cpu.pc, pstate := s.cpu.pstate, mem := s.cpu.mem} = s.cpu ∧
  t.cpu.mem.perm = s.cpu.mem.perm ∧ t.extent = s.extent ∧ t.outside = s.outside

def machine (os : OS) : Model os.profile where
  State := State
  image := (words.flatMap Program.wordToBytesLE).map UInt8.ofBitVec
  entry := Loaded os
  key := key
  outside := State.outside
  run := fun l s es t => Steps l.actualEntry (continuation l) s.cpu es t.cpu ∧
    t.extent = s.extent ∧ t.outside = s.outside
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

end Quic.CvPut.ARM64
