import Expected.QuicRingFreeContract
import Requirements.QuicRingFreeX86_64Equal

namespace Quic.RingFree.X86_64

open X86 Quic.Put24.Contract Registered

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

structure LoadedEntry (os : OS) (load : Load os.profile) (s : Cpu) : Type where
  readable : Val → Prop
  writable : Val → Prop
  executable : Val → Prop
  core : EqualEntry s load.actualEntry readable writable executable
  link : s.mem.readSize .q s.regs.rsp = load.actualCall + 5
  continuationExtent : (Baseline.Region.mk load.actualCall 11).Valid
  executableContinuation : ∀ i, i < 6 → executable (load.actualCall + 5 + BitVec.ofNat 64 i)
  protectedCall : (Baseline.Region.mk s.regs.rsi 8).Disjoint ⟨load.actualCall, 11⟩

def registered (os : OS) : Machine os.profile where
  State := Cpu
  Memory := Mem
  image := byteImage
  admitted := fun load s => Nonempty (LoadedEntry os load s)
  publicKey := fun load s => ⟨load.actualEntry, s.regs.rdi, s.regs.rsi, s.regs.rsp, load.actualCall + 5⟩
  fetched := fun load s events t => runFetched load.actualEntry s 7 = some t ∧ events = modeledTrace s
  count := fun s => s.mem.readSize .q (s.regs.rdi + 0x8a8)
  capacity := fun s => s.mem.readSize .q (s.regs.rdi + 0x898)
  memory := Cpu.mem
  store := fun s => s.mem.writeSize .q s.regs.rsi
  outputBytes := fun s t i => some (t.mem.read (s.regs.rsi + BitVec.ofNat 64 i))
  status := fun s => some s.regs.rax
  returned := fun load s t => t.rip = load.actualCall + 5 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
    t.ms = none ∧ nonvolatile t = nonvolatile s ∧ ambient t = ambient s

def LinuxExpected : Prop := Baseline.Equal (registered .linux).Requirements
def WindowsExpected : Prop := Baseline.Equal (registered .windows).Requirements
def MacosExpected : Prop := Baseline.Equal (registered .macos).Requirements

end Quic.RingFree.X86_64
