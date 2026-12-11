import Expected.QuicCrxTouchesBaseline
import Models.QuicCrxTouchesARM64

namespace Quic.CrxTouches.ARM64

open Arm64 Quic.Baseline Registered
open Quic.Put24.Contract (Profile Load Event)

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

def key {p : Profile} (load : Load p) (s : State) : Public :=
  ⟨reg s 0, reg s 1, reg s 2, s.sp, load.actualEntry, returnPC load⟩

def observe (s : State) (site : Nat) : Obs :=
  ⟨⟨.fetch, s.pc, 4⟩, (match site with
    | 0 => [⟨.read, reg s 0, 8⟩]
    | 1 => [⟨.read, reg s 1, 16⟩]
    | 4 => [⟨.read, reg s 0, 16⟩]
    | 11 => [⟨.write, reg s 2, 8⟩]
    | _ => []), []⟩

def transition (base : Word) (s : State) (o : Obs) (t : State) : Prop :=
  ∃ site : Fin words.length, s.pc = atSite base site ∧
    o = observe s site ∧ s.status = .Running ∧ Step (program base) s t

def permittedRead (mem : Memory) (region : Region) : Prop :=
  mem.canRead region.base region.size = true

structure Admitted (os : OS) (load : Load os.profile) (s : State) : Prop where
  linked : Linked os.profile load s.mem.read8
  pc : s.pc = load.actualEntry
  live : s.status = .Running
  image : HasImage load.actualEntry s.mem
  recv : permittedRead s.mem (key load s).receivedLoan
  params : permittedRead s.mem (key load s).queryLoan
  output : s.mem.canWrite (reg s 2) 8 = true
  continuation : reg s 30 = returnPC load
  continuationAligned : (returnPC load).toNat % 4 = 0

def registered (os : OS) : Model os.profile where
  Invocation := State
  State := State
  image := (words.flatMap Arm64.Program.wordToBytesLE).map UInt8.ofBitVec
  key := key
  initial := id
  admitted := Admitted os
  step := fun load _ => transition load.actualEntry
  before := fun s => s.mem.read8
  after := fun _ t => t.mem.read8
  complete := fun load _ t => t.pc = returnPC load
  abi := fun load s t => t.pc = returnPC load ∧ t.sp = s.sp ∧ t.status = .Running ∧
    ∀ r : BitVec 5, 8 ≤ r.toNat → reg t r = reg s r
  status := fun t => reg t 0
  bound := 46

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.CrxTouches.ARM64
