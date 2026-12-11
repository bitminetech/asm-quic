import Expected.QuicPTOPeriodUncappedBaseline
import Expected.QuicPTOPeriodUncappedARM64Equal

namespace Quic.PTOPeriodUncapped.ARM64

open Arm64 Registered
inductive OS where | linux | macos | windows

def OS.profile : OS → Linked.Profile
  | .linux => .linuxArm
  | .macos => .macosArm
  | .windows => .windowsArm

def imageBytes : List UInt8 :=
  words.flatMap fun word => [0, 8, 16, 24].map fun n => UInt8.ofNat ((word >>> n).toNat)

def model (os : OS) : Target os.profile where
  State := State
  Memory := Memory
  image := imageBytes
  publicView := fun s => ⟨s.pc, ptr s 30, args s, inputs s, none⟩
  entry := fun load s => Entry load.base s ∧ ptr s 30 = load.returnPC ∧
    LoadedCall load s.mem.read8 (ptr s 2)
  trace := fun s => fullTrace s.pc s
  fetched := fun s trace t => Fetched (program s.pc) s trace t
  memory := State.mem
  status := fun t => ptr t 0
  referenceMemory := referenceMemory
  returned := NormalReturn
  pc := State.pc

def LinuxBaseline : Prop := Quic.Baseline.Equal (requirements OS.linux.profile (model .linux))
def MacosBaseline : Prop := Quic.Baseline.Equal (requirements OS.macos.profile (model .macos))
def WindowsBaseline : Prop := Quic.Baseline.Equal (requirements OS.windows.profile (model .windows))

end Quic.PTOPeriodUncapped.ARM64
