import Expected.QuicSlotBaseline
import Expected.QuicSlotARM64Integration

noncomputable section
namespace Quic.Slot.ARM64

open Arm64
open Quic.Baseline
open Quic.Put24.Contract (Profile Load Fits)
open Quic.Slot.Registered

inductive OS where | linux | windows | macos
def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

def ptrs (s : State) : Pointers :=
  ⟨(s.readReg64 (.gpr 4)), (s.readReg64 (.gpr 0)), (s.readReg64 (.gpr 1)),
   (s.readReg64 (.gpr 2)), (s.readReg64 (.gpr 3)), (s.readReg64 (.gpr 5)), s.sp⟩

def values (s : State) : Inputs :=
  ⟨readInput s 0, readInput s 1, readInput s 2, readInput s 3, project s⟩

structure Ready (os : OS) (l : Load os.profile) (k : TableKind) (s : State) : Prop where
  entry : Entry l.actualEntry s
  target : s.readReg64 (.gpr 30) = l.actualCall + 4
  linked : LinkedCall os.profile l s.mem.read8 (fun a n => s.mem.canExec a n = true)
    k (s.readReg64 (.gpr 4)) s.sp
    (s.readReg64 (.gpr 0)) (s.readReg64 (.gpr 1)) (s.readReg64 (.gpr 2))
    (s.readReg64 (.gpr 3)) (s.readReg64 (.gpr 5))

def registered (os : OS) : Machine os.profile where
  Input := State
  State := State
  ptr := ptrs
  values := values
  ready := Ready os
  runs := fun l s trace t => Complete l.actualEntry s trace t
  status := fun t => some (t.readReg64 (.gpr 0))
  bytes := ByteEffects
  returned := ReturnEffects
  regions := DataRegions
  integration := CallerExpected

def LinuxExpected : Prop := Equal (Registered.requirements (registered .linux))
def WindowsExpected : Prop := Equal (Registered.requirements (registered .windows))
def MacosExpected : Prop := Equal (Registered.requirements (registered .macos))

end Quic.Slot.ARM64
