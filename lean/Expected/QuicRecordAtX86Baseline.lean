import Expected.QuicRecordAtContract
import Requirements.QuicRecordAtX86_64Equal

namespace Quic.RecordAt.X86_64

open X86 Quic.Put24.Contract Registered

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

def inputWords (s : Cpu) : Input :=
  ⟨s.mem.readSize .q (s.regs.rdi + 0x890), s.mem.readSize .q (s.regs.rdi + 0x898),
    s.mem.readSize .q (s.regs.rdi + 0x8a0), s.mem.readSize .q s.regs.rsi⟩

structure LoadedEntry (os : OS) (load : Load os.profile) (s : Cpu) where
  readable : Val → Prop
  writable : Val → Prop
  executable : Val → Prop
  core : EqualEntry s load.actualEntry readable writable executable
  position : Position (inputWords s)
  link : s.mem.readSize .q s.regs.rsp = load.actualCall + 5
  linked : LinkedCall os.profile load s.mem.read
  continuationExtent : (Baseline.Region.mk load.actualCall (callExtent os.profile)).Valid
  executableCall : ∀ i, i < callExtent os.profile → executable (load.actualCall + BitVec.ofNat 64 i)
  protectedCall : (Baseline.Region.mk s.regs.rdx 8).Disjoint ⟨load.actualCall, callExtent os.profile⟩

def registered (os : OS) : Machine os.profile where
  State := Cpu
  Memory := Mem
  image := byteImage
  admitted := fun load s => Nonempty (LoadedEntry os load s)
  publicKey := fun load s => ⟨load.actualEntry, s.regs.rdi, s.regs.rsi, s.regs.rdx,
    s.regs.rsp, load.actualCall + 5⟩
  fetched := fun load s events t => runFetched load.actualEntry s 10 = some t ∧ events = modeledTrace s
  input := inputWords
  memory := Cpu.mem
  store := fun s => s.mem.writeSize .q s.regs.rdx
  outputBytes := fun s t i => some (t.mem.read (s.regs.rdx + BitVec.ofNat 64 i))
  frame := fun s t => ∀ a, (∀ i, i < 8 → a ≠ s.regs.rdx + BitVec.ofNat 64 i) →
    t.mem.read a = s.mem.read a
  status := fun s => some s.regs.rax
  returned := fun load s t => t.rip = load.actualCall + 5 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
    t.ms = none ∧ nonvolatile t = nonvolatile s ∧ ambient t = ambient s

def LinuxExpected : Prop := Baseline.Equal (registered .linux).Requirements
def WindowsExpected : Prop := Baseline.Equal (registered .windows).Requirements
def MacosExpected : Prop := Baseline.Equal (registered .macos).Requirements

end Quic.RecordAt.X86_64
