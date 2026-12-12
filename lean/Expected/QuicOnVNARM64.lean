import Arm64.Trusted.ISA.Semantics
import Expected.QuicOnVNContract

namespace Quic.OnVN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Profile Load)

inductive OS where | linux | macos | windows

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .macos => .macosArm
  | .windows => .windowsArm

abbrev reg (s : State) (n : BitVec 5) : Word := s.readReg64 (.gpr n)

def words : List (BitVec 32) :=
  [0xf9400042, 0xb40003e2, 0xf240045f, 0x540003a1, 0xf9400823, 0xb5000363,
   0xf9400423, 0xf100047f, 0x54000301, 0xf9402424, 0xf275049f, 0x540002a1,
   0x52a02005, 0xb9400003, 0x6b05007f, 0x54000220, 0x91001000, 0xf1001042,
   0x54ffff61, 0xb27e0084, 0x9276f884, 0xf9002424, 0xd2800083, 0xf9000423,
   0xf900283f, 0xd28000e3, 0xf9002c23, 0xf9047c3f, 0x92800003, 0xf9048023,
   0xf904903f, 0xf9049423, 0xd2800000, 0xd65f03c0]

def program (base : Word) : Program := Program.ofWords base words

def site (base : Word) (i : Nat) : Word := atOffset base (4 * i)

def Image (base : Word) (mem : Memory) : Prop :=
  ∀ i : Fin words.length,
    let a := site base i
    a.toNat % 4 = 0 ∧ mem.canExec a 4 = true ∧ mem.read32 a = words[i.val]

def observe (i : Instr) (s : State) : Observation :=
  let pc := s.pc
  let fetch := Quic.Put24.Contract.Event.mk .fetch pc 4
  match i with
  | .ldr _ w _ _ a => ⟨fetch, some ((evalAddrMode s a).1,w.bytes), none⟩
  | .str w _ a => ⟨fetch, none, some ((evalAddrMode s a).1,w.bytes)⟩
  | _ => ⟨fetch, none, none⟩

/-- Each transition fetches and decodes bytes from the current machine memory. -/
inductive Steps (base resume : Word) : State → List Observation → State → Prop where
  | returned (s : State) : s.pc = resume → Steps base resume s [] s
  | step {s t : State} {i : Instr} {rest : List Observation} :
      s.pc ≠ resume → s.status = .Running →
      (program base).fetchMem s.mem s.pc = some i →
      Steps base resume ((program base).evalInst i s) rest t →
      Steps base resume s (observe i s :: rest) t

def key {p : Profile} (l : Load p) (s : State) : Public :=
  let c := readConnection s.mem.read64 (reg s 1)
  ⟨l.actualEntry, returnAddress l, reg s 0, reg s 1, reg s 2, s.sp,
    wireBytes (UInt8.ofBitVec ∘ s.mem.read8) (reg s 0) (s.mem.read64 (reg s 2)).toNat,
    c.role, c.state, c.flags &&& 6144⟩

def PermissionsAgree (entry live : Memory) : Prop := live.perm = entry.perm

structure Loaded (os : OS) (l : Load os.profile) (s : State) : Prop where
  linkEntry : l.linkedEntry = linkedEntry os.profile
  linkCall : l.linkedCall = linkedCall os.profile
  pc : s.pc = l.actualEntry
  live : s.status = .Running
  link : reg s 30 = returnAddress l
  stackAlign : s.sp.toNat % 16 = 0
  geometry : Geometry os.profile (key l s)
  loan : ∃ outside, Borrowed os.profile (key l s) outside
  image : Image l.actualEntry s.mem
  returnExec : s.mem.canExec (returnAddress l) 4 = true
  returnAlign : (returnAddress l).toNat % 4 = 0
  countRead : s.mem.canRead (reg s 2) 8 = true
  wireRead : ∀ i, i + 4 ≤ (s.mem.read64 (reg s 2)).toNat →
    s.mem.canRead (atOffset (reg s 0) i) 4 = true
  fieldRead : ∀ i, i ∈ [roleOffset, stateOffset, flagsOffset] →
    s.mem.canRead (atOffset (reg s 1) i) 8 = true
  fieldWrite : ∀ i, i ∈ (fields (readConnection s.mem.read64 (reg s 1))).map Prod.fst →
    s.mem.canWrite (atOffset (reg s 1) i) 8 = true

def applyWrites (s : State) (writes : List (Nat × Word)) : Memory :=
  writes.foldl (fun m (i,w) => m.write64 (atOffset (reg s 1) i) w) s.mem

def frame (s t : State) : Prop :=
  (∀ r : BitVec 5, 5 < r.toNat → t.regs.read r = s.regs.read r) ∧
  {t with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem} = s

def machine (os : OS) : Machine os.profile where
  State := State
  Memory := Memory
  image := (words.flatMap Program.wordToBytesLE).map UInt8.ofBitVec
  entry := Loaded os
  key := key
  run := fun l => Steps l.actualEntry (returnAddress l)
  initialMemory := State.mem
  status := (reg · 0)
  returned := fun l s t => t.pc = returnAddress l ∧ t.sp = s.sp ∧ t.status = .Running ∧ frame s t
  read := (·.mem.read64)
  applyWrites := applyWrites
  normalEvents := fun trace => ∀ e ∈ trace, e.fetch.kind = .fetch

def LinuxEqual : Prop := Baseline.Equal (machine .linux).Requirements

def MacosEqual : Prop := Baseline.Equal (machine .macos).Requirements

def WindowsEqual : Prop := Baseline.Equal (machine .windows).Requirements

end Quic.OnVN.ARM64
