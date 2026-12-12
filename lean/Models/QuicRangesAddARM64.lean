import Arm64.Trusted.ISA.Semantics
import Expected.QuicRangesAddImages

namespace Quic.RangesAdd.ARM64

open Arm64 Quic.Baseline Quic.RangesAdd.Registered
open Quic.Put24.Contract (Profile Load)

def words : List (BitVec 32) :=
  [0xf9400826, 0xf10010df, 0x54000060, 0xf10018df, 0x54000a81, 0x39400003,
   0xeb06007f, 0x54000a28, 0xf9400422, 0xf9400021, 0xeb02003f, 0x540009a8,
   0x91002004, 0x8b031085, 0xeb05009f, 0x54000320, 0xf9400488, 0xeb01011f,
   0x54000062, 0x91004084, 0x17fffffa, 0xf9400087, 0xeb0200ff, 0x54000228,
   0xeb0100ff, 0x9a8130e1, 0xeb02011f, 0x9a828102, 0x91004086, 0xeb0500df,
   0x540004c0, 0xf94000c7, 0xeb0200ff, 0x54000468, 0xf94004c8, 0xeb02011f,
   0x9a828102, 0x910040c6, 0xd1000463, 0x17fffff6, 0xeb06007f, 0x54000160,
   0x91000463, 0xaa0503e6, 0xeb0400df, 0x540004c0, 0xd10040c6, 0xf94000c7,
   0xf94004c8, 0xf90008c7, 0xf9000cc8, 0x17fffff9, 0xf10010df, 0x540004a1,
   0xeb05009f, 0x54000041, 0xd1004084, 0xf85f00a7, 0xeb0100ff, 0x9a8130e1,
   0xf85f80a8, 0xeb02011f, 0x9a828102, 0xd1002083, 0xcb000063, 0xd344fc63,
   0x91000463, 0xaa0503e6, 0x91004087, 0xeb0600ff, 0x540001a0, 0xeb0500ff,
   0x54000160, 0xeb0500df, 0x54000041, 0xd10040c6, 0xf94000c8, 0xf90000e8,
   0xf94004c8, 0xf90004e8, 0x910040c6, 0x910040e7, 0x17fffff5, 0xf9000081,
   0xf9000482, 0x39000003, 0xd2800000, 0xd65f03c0, 0xd2800040, 0xd65f03c0,
   0xd2800020, 0xd65f03c0]

def image : List UInt8 := (words.flatMap Program.wordToBytesLE).map UInt8.ofBitVec

def program (base : Word) : Program := Program.ofWords base words

def reg (s : State) (n : BitVec 5) : Word := s.readReg64 (.gpr n)

def memoryBytes (m : Memory) : ByteMemory := fun a =>
  if a < 2^64 then UInt8.ofBitVec (m.read8 (BitVec.ofNat 64 a)) else 0

/-- Observations are derived from the instruction fetched at the running PC. -/
def observe (inst : Instr) (s : State) : Quic.CrxTouches.Registered.Obs :=
  ⟨⟨.fetch, s.pc, 4⟩, (match inst with
    | .ldr _ size _ _ addr => [⟨.read, (evalAddrMode s addr).1, size.bytes⟩]
    | .str size _ addr => [⟨.write, (evalAddrMode s addr).1, size.bytes⟩]
    | _ => []), []⟩

def transition (base continuation : Word) (s : State)
    (trace : Quic.CrxTouches.Registered.Obs) (t : State) : Prop :=
  s.pc ≠ continuation ∧ s.status = .Running ∧
  ∃ inst, (program base).fetchMem s.mem s.pc = some inst ∧
    trace = observe inst s ∧ t = (program base).evalInst inst s

def HasImage (base : Word) (memory : Memory) : Prop :=
  ∀ i : Fin words.length,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
      memory.read32 address = words[i.val]

def regionAllows (access : Word → Nat → Bool) (r : Region) : Prop :=
  ∀ i width, i + width ≤ r.size → access (r.base + BitVec.ofNat 64 i) width = true

def layout {p : Profile} (load : Load p) (s : State) : Layout :=
  ⟨reg s 0, reg s 1, s.sp, load.actualEntry, load.actualCall + 4⟩

structure Admitted (p : Profile) (load : Load p) (s : State) : Prop where
  linked : Linked p load (memoryBytes s.mem) (layout load s)
  pc : s.pc = load.actualEntry
  live : s.status = .Running
  image : HasImage load.actualEntry s.mem
  listRead : regionAllows s.mem.canRead (listLoan (memoryBytes s.mem) (layout load s))
  listWrite : regionAllows s.mem.canWrite (listLoan (memoryBytes s.mem) (layout load s))
  params : regionAllows s.mem.canRead (requestLoan (layout load s))
  continuation : reg s 30 = (layout load s).continuation
  continuationAligned : (layout load s).continuation.toNat % 4 = 0

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

def registered (os : OS) : Model os.profile where
  Entry := State
  State := State
  image := image
  layout := layout
  initial := id
  admitted := Admitted os.profile
  step := fun load s => transition load.actualEntry (layout load s).continuation
  before := fun s => memoryBytes s.mem
  after := fun _ s => memoryBytes s.mem
  complete := fun load s t => t.pc = (layout load s).continuation
  abi := fun load s t => t.pc = (layout load s).continuation ∧ t.sp = s.sp ∧
    t.status = .Running ∧ ∀ r : BitVec 5, 9 ≤ r.toNat → reg t r = reg s r
  status := fun s => reg s 0
  bound := 256

end Quic.RangesAdd.ARM64
