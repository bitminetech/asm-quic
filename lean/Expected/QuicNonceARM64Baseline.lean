import Expected.QuicNonceContract
import Requirements.QuicNonceARM64

namespace Quic.Nonce.ARM64

open Arm64 Quic.Put24.Contract Registered
open Quic.Vlen.ARM64 (Observation run)

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

structure LoadedEntry (os : OS) (load : Load os.profile) (s : State) : Prop where
  core : Entry load.actualEntry s
  link : s.readReg64 .lr = load.actualCall + 4
  callExtent : (Baseline.Region.mk load.actualCall 8).Valid
  executableCall : s.mem.canExec load.actualCall 4 = true
  executableContinuation : s.mem.canExec (load.actualCall + 4) 4 = true
  protectedCall : (Baseline.Region.mk (s.readReg64 .x2) 16).Disjoint ⟨load.actualCall,8⟩

def publicKey (os : OS) (load : Load os.profile) (s : State) : Key :=
  ⟨load.actualEntry, s.readReg64 .x0, s.readReg64 .x1, s.readReg64 .x2, s.sp, load.actualCall + 4⟩

def observations (p : Profile) (k : Key) : List Observation :=
  (trace p k).flatMap (fun (pc, read, write) =>
    [.fetch pc] ++ (read.toList.map fun (a,w) => .read a w) ++
      (write.toList.map fun (a,w) => .write a w)) ++ [.returnTo k.continuation]

def registered (os : OS) : Machine os.profile where
  State := State
  Result := State
  image := imageBytes
  admitted := LoadedEntry os
  key := publicKey os
  fetched := fun load s t => ∃ events, run (program load.actualEntry) 12 s = some (t, events)
  observed := fun load s =>
    ((run (program load.actualEntry) 12 s).map Prod.snd) = some (observations os.profile (publicKey os load s))
  iv := iv
  number := number
  output := fun s t i => some (t.mem.read8 (s.readReg64 .x2 + BitVec.ofNat 64 i.val))
  frame := Frame
  status := fun s => some (s.readReg64 .x0)
  returned := fun load s t => ABI s t ∧ t.pc = load.actualCall + 4

def LinuxExpected : Prop := Baseline.Equal (registered .linux).Requirements
def WindowsExpected : Prop := Baseline.Equal (registered .windows).Requirements
def MacosExpected : Prop := Baseline.Equal (registered .macos).Requirements

end Quic.Nonce.ARM64
