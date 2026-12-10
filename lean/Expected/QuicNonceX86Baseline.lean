import Expected.QuicNonceContract
import Requirements.QuicNonceX86_64

namespace Quic.Nonce.X86_64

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
  core : Entry s load.actualEntry readable writable executable
  link : s.mem.readSize .q s.regs.rsp = load.actualCall + 5
  callExtent : (Baseline.Region.mk load.actualCall 10).Valid
  executableCall : ∀ i, i < 10 → executable (load.actualCall + BitVec.ofNat 64 i)
  protectedCall : (Baseline.Region.mk s.regs.rdx 16).Disjoint ⟨load.actualCall,10⟩

def publicKey (os : OS) (load : Load os.profile) (s : Cpu) : Key :=
  ⟨load.actualEntry, s.regs.rdi, s.regs.rsi, s.regs.rdx, s.regs.rsp, load.actualCall + 5⟩

def registered (os : OS) : Machine os.profile where
  State := Cpu
  Result := Cpu
  image := byteImage
  admitted := fun load s => Nonempty (LoadedEntry os load s)
  key := publicKey os
  fetched := fun load s t => runFetched load.actualEntry s 14 = some t
  observed := fun load s => modeledTrace s = Registered.trace os.profile (publicKey os load s)
  iv := iv
  number := number
  output := fun s t i => some (t.mem.read (s.regs.rdx + BitVec.ofNat 64 i.val))
  frame := fun s t => ∀ a, (∀ i, i < 16 → a ≠ s.regs.rdx + BitVec.ofNat 64 i) →
    t.mem.read a = s.mem.read a
  status := fun s => some s.regs.rax
  returned := fun load s t => t.rip = load.actualCall + 5 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
    t.ms = none ∧ nonvolatile t = nonvolatile s ∧ ambient t = ambient s

def LinuxExpected : Prop := Baseline.Equal (registered .linux).Requirements
def WindowsExpected : Prop := Baseline.Equal (registered .windows).Requirements
def MacosExpected : Prop := Baseline.Equal (registered .macos).Requirements

end Quic.Nonce.X86_64
