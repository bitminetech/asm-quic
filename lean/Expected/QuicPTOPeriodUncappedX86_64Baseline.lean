import Expected.QuicPTOPeriodUncappedBaseline
import Expected.QuicPTOPeriodUncappedX86_64Equal

namespace Quic.PTOPeriodUncapped.X86_64

open X86 Registered
inductive OS where | linux | macos | windows

def OS.profile : OS → Linked.Profile
  | .linux => .linuxX86
  | .macos => .macosX86
  | .windows => .windowsX86

def model (os : OS) : Target os.profile where
  State := Cpu
  Memory := Mem
  image := byteImage
  publicView := fun s => ⟨s.rip, s.mem.readSize .q s.regs.rsp, arguments s, inputs s, some s.regs.rsp⟩
  entry := fun load s => (∃ r w x, Entry load.base s r w x ∧ PeriodIO s r) ∧
    s.mem.readSize .q s.regs.rsp = load.returnPC ∧
    LoadedCall load (fun a => (s.mem.readSize .b a).truncate 8) s.regs.rdx
  trace := fun s => fullTrace s.rip s
  fetched := fun s trace t => FetchedFull s.rip s trace t
  memory := Cpu.mem
  status := fun t => t.regs.rax
  referenceMemory := referenceMemory
  returned := NormalReturn
  pc := Cpu.rip

def LinuxBaseline : Prop := Quic.Baseline.Equal (requirements OS.linux.profile (model .linux))
def MacosBaseline : Prop := Quic.Baseline.Equal (requirements OS.macos.profile (model .macos))
def WindowsBaseline : Prop := Quic.Baseline.Equal (requirements OS.windows.profile (model .windows))

end Quic.PTOPeriodUncapped.X86_64
