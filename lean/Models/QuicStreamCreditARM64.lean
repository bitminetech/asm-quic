import Arm64.Trusted.ISA.Semantics
import Expected.QuicStreamCreditBaseline

namespace Quic.StreamCredit.ARM64

open Arm64 Baseline
open Quic.Put24.Contract (Profile Load)

def words : List (BitVec 32) :=
  [0x92f8000f, 0xf9401849, 0xf278013f, 0x54000241, 0xf940a44a, 0xb100055f,
   0x540001e1, 0xf940380a, 0xf9409c4b, 0xf940a84c, 0xcb0b018d, 0xeb4a05bf,
   0x54000128, 0x8b0a016b, 0xeb0f017f, 0x9a8f916b, 0xeb0c017f, 0x54000089,
   0xf900a84b, 0xb2740129, 0xf9001849, 0xf940340a, 0xf944302b, 0xf944282c,
   0xcb0b018d, 0xeb4a05bf, 0x54000148, 0x8b0a016b, 0xeb0f017f, 0x9a8f916b,
   0xeb0c017f, 0x540000a9, 0xf904282b, 0xf9402429, 0xb2790129, 0xf9002429,
   0xd2800000, 0xd65f03c0]

def image : List UInt8 :=
  (words.flatMap Program.wordToBytesLE).map UInt8.ofBitVec

def program (base : Address) : Program := Program.ofWords base words [] noSyscalls

def site (base : Address) (i : Nat) : Address := address base (4*i)

def HasImage (base : Address) (m : Memory) : Prop :=
  ∀ i : Fin words.length,
    let pc := site base i.val
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = words[i.val]

def observation (inst : Instr) (s : Arm64.State) : Access :=
  match inst with
  | .ldr _ size _ _ mode => ⟨s.pc, 4, some ((evalAddrMode s mode).1, size.bytes), none⟩
  | .str size _ mode => ⟨s.pc, 4, none, some ((evalAddrMode s mode).1, size.bytes)⟩
  | _ => ⟨s.pc, 4, none, none⟩

/-- A step fetches the next word from live executable memory. -/
inductive Executes (base stop : Address) : List Access → Arm64.State → Arm64.State → Prop where
  | done (s : Arm64.State) (ret : s.pc = stop) : Executes base stop [] s s
  | step {es : List Access} {s t : Arm64.State} {inst : Instr}
      (live : s.status = .Running) (notReturned : s.pc ≠ stop)
      (fetch : (program base).fetchMem s.mem s.pc = some inst)
      (tail : Executes base stop es ((program base).evalInst inst s) t) :
      Executes base stop (observation inst s :: es) s t

inductive OS where | linux | macos | windows

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .macos => .macosArm
  | .windows => .windowsArm

def buffers (s : Arm64.State) : Buffers :=
  ⟨s.readReg64 .x0, s.readReg64 .x1, s.readReg64 .x2⟩

def publicKey {os : OS} (l : Load os.profile) (s : Arm64.State) : Public :=
  ⟨l.actualEntry, returnPC l, s.sp, buffers s,
    readState s.mem.read64 (buffers s), readWindows s.mem.read64 (buffers s)⟩

structure Loaded (os : OS) (l : Load os.profile) (s : Arm64.State) : Prop where
  identity : l.linkedEntry = linkedEntry os.profile ∧ l.linkedCall ∈ linkedCalls os.profile
  geometry : Geometry os.profile (publicKey (os := os) l s)
  pc : s.pc = l.actualEntry
  running : s.status = .Running
  image : HasImage l.actualEntry s.mem
  readable : ∀ a ∈ readAddresses (buffers s), s.mem.canRead a 8 = true
  writable : ∀ a ∈ writeAddresses (buffers s), s.mem.canWrite a 8 = true
  stackAligned : s.sp.toNat % 16 = 0
  link : s.readReg64 .lr = returnPC l
  linkExecutable : s.mem.canExec (returnPC l) 4 = true
  returnOutside : ¬ (codeRegion os.profile (publicKey (os := os) l s)).Contains (returnPC l)

def preserved (s t : Arm64.State) : Prop :=
  (∀ i : BitVec 5, i ≠ 0 → i ≠ 9 → i ≠ 10 → i ≠ 11 → i ≠ 12 → i ≠ 13 → i ≠ 15 →
    t.regs.read i = s.regs.read i) ∧
  { t with regs := s.regs, mem := s.mem, pstate := s.pstate, pc := s.pc } = s

def registered (os : OS) : Model os.profile where
  State := Arm64.State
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

end Quic.StreamCredit.ARM64
