import Expected.QuicPNDecodeContract
import Requirements.QuicPNDecodeX86_64Fixed

namespace Quic.PNDecode.X86_64Fixed

open X86 Quic.Put24.Contract Registered

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

structure LoadedEntry (os : OS) (load : Load os.profile) (s : Cpu) where
  readable : Val → Prop
  writable : Val → Prop
  executable : Val → Prop
  core : Entry load.actualEntry s readable writable executable
  link : s.mem.readSize .q s.regs.rsp = load.actualCall + 5
  linked : LinkedCall os.profile load s.mem.read
  callExtentValid : (Baseline.Region.mk load.actualCall (callExtent os.profile)).Valid
  executableCall : ∀ i, i < callExtent os.profile → executable (load.actualCall + BitVec.ofNat 64 i)
  protectedCall : (Baseline.Region.mk (argument s 3) 8).Disjoint ⟨load.actualCall, callExtent os.profile⟩

def registered (os : OS) : Machine os.profile where
  State := Cpu
  Memory := Mem
  image := byteImage
  admitted := fun load s => Nonempty (LoadedEntry os load s)
  publicKey := fun load s => ⟨load.actualEntry, argument s 0, argument s 1, argument s 2,
    argument s 3, s.regs.rsp, load.actualCall + 5⟩
  fetched := fun load s events t => Fetched load.actualEntry s events t ∧ events.length = 55
  input := fun s => ⟨readArgument s 0, readArgument s 1, readArgument s 2⟩
  memory := Cpu.mem
  store := fun s => s.mem.writeSize .q (argument s 3)
  outputBytes := fun s t i => some (t.mem.read (argument s 3 + BitVec.ofNat 64 i))
  frame := fun s t => ∀ a, (∀ i, i < 8 → a ≠ argument s 3 + BitVec.ofNat 64 i) →
    t.mem.read a = s.mem.read a
  status := fun s => some s.regs.rax
  returned := fun load s t =>
    t.rip = load.actualCall + 5 ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none ∧
      nonvolatile t = nonvolatile s ∧ ambient t = ambient s

def LinuxExpected : Prop := Baseline.Equal (registered .linux).Requirements
def WindowsExpected : Prop := Baseline.Equal (registered .windows).Requirements
def MacosExpected : Prop := Baseline.Equal (registered .macos).Requirements

end Quic.PNDecode.X86_64Fixed
