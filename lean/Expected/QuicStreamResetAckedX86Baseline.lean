import Expected.QuicStreamResetAckedContract
import Requirements.QuicStreamResetAckedX86_64Equal

namespace Quic.StreamResetAcked.X86_64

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
  continuationWidth : Nat
  linked : LinkedCall os.profile load continuationWidth
  continuationExtent : (Baseline.Region.mk load.actualCall (5 + continuationWidth)).Valid
  executableCall : ∀ i, i < 5 + continuationWidth → executable (load.actualCall + BitVec.ofNat 64 i)
  protectedCall : (Baseline.Region.mk s.regs.rdi 8).Disjoint ⟨load.actualCall, 5 + continuationWidth⟩

def registered (os : OS) : Machine os.profile where
  State := Cpu
  Memory := Mem
  image := byteImage
  admitted := fun load s => Nonempty (LoadedEntry os load s)
  publicKey := fun load s => ⟨load.actualEntry, s.regs.rdi, s.regs.rdi, s.regs.rsp, load.actualCall + 5⟩
  fetched := fun load s events t => runFetched load.actualEntry s 3 = some t ∧ events = modeledTrace s
  prior := fun s => s.mem.readSize .q s.regs.rdi
  memory := Cpu.mem
  store := fun s => s.mem.writeSize .q s.regs.rdi
  outputBytes := fun s t i => some (t.mem.read (s.regs.rdi + BitVec.ofNat 64 i))
  frame := fun s t => ∀ a, (∀ i, i < 8 → a ≠ s.regs.rdi + BitVec.ofNat 64 i) →
    t.mem.read a = s.mem.read a
  status := fun s => some s.regs.rax
  returned := fun load s t => t.rip = load.actualCall + 5 ∧ t.regs = {s.regs with rax := 0, rsp := s.regs.rsp + 8} ∧
    t.ms = none ∧ ambient t = ambient s

def LinuxExpected : Prop := Baseline.Equal (registered .linux).Requirements
def WindowsExpected : Prop := Baseline.Equal (registered .windows).Requirements
def MacosExpected : Prop := Baseline.Equal (registered .macos).Requirements

end Quic.StreamResetAcked.X86_64
