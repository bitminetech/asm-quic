import Expected.QuicVlenContract
import Requirements.QuicVlenX86_64

namespace Quic.Vlen.X86_64

open X86 Quic.Put24.Contract Registered

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

def memoryImage (base : Val) (memory : Mem) : List UInt8 :=
  (List.range bytes.length).map fun offset =>
    UInt8.ofBitVec (memory.read (base + BitVec.ofNat 64 offset))

def fetch (base : Val) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop ((s.rip - base).toNat))

/-- The local decoder operates on a pure image view of total x86lean memory. -/
def runFetched (base : Val) (s : Cpu) : Nat → Option (Cpu × List Val)
  | 0 => some (s, [])
  | n + 1 => do
      let (prior, pcs) ← runFetched base s n
      if prior.stopped then none else
        let instruction ← fetch base prior
        pure (step instruction prior, pcs ++ [prior.rip])

def ambient (s : Cpu) := (s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx, s.flags.df)

structure LoadedEntry (os : OS) (load : Load os.profile) (s : Cpu) : Type where
  readable : Val → Prop
  writable : Val → Prop
  executable : Val → Prop
  core : Entry load.actualEntry s
  image : memoryImage load.actualEntry s.mem = bytes
  inputReadable : ∀ i < 8, readable (s.regs.rdi + BitVec.ofNat 64 i)
  stackReadable : ∀ i < 8, readable (s.regs.rsp + BitVec.ofNat 64 i)
  outputWritable : ∀ i < 8, writable (s.regs.rsi + BitVec.ofNat 64 i)
  codeExecutable : ∀ i < bytes.length, executable (load.actualEntry + BitVec.ofNat 64 i)
  link : s.mem.readSize .q s.regs.rsp = load.actualCall + 5
  continuationSize : Nat
  continuationLength : continuationSize = 3 ∨ continuationSize = 5
  callExtent : (Baseline.Region.mk load.actualCall (5 + continuationSize)).Valid
  executableCall : ∀ i < 5 + continuationSize, executable (load.actualCall + BitVec.ofNat 64 i)
  protectedCall : (outputRegion s).Disjoint ⟨load.actualCall, 5 + continuationSize⟩

def registered (os : OS) : Machine os.profile where
  State := Cpu
  Memory := Mem
  image := bytes
  admitted := fun load s => Nonempty (LoadedEntry os load s)
  publicKey := fun load s => ⟨⟨load.actualEntry, s.regs.rdi, s.regs.rsi, s.regs.rsp,
    load.actualCall + 5⟩, selectedWidth (s.mem.readSize .q s.regs.rdi)⟩
  fetched := fun load s pcs t => runFetched load.actualEntry s (fuel s) = some (t, pcs)
  value := fun s => s.mem.readSize .q s.regs.rdi
  bound := fun ⟨entry⟩ => entry.core.2.2.2.2.2.2.2.2.2.2.2.2.1
  memory := Cpu.mem
  store := fun s => s.mem.writeSize .q s.regs.rsi
  outputBytes := fun s t i => some (t.mem.read (s.regs.rsi + BitVec.ofNat 64 i))
  status := fun s => some s.regs.rax
  returned := fun load s t => t.rip = load.actualCall + 5 ∧ t.ms = none ∧
    t.regs = {s.regs with rax := 0, rdx := s.mem.readSize .q s.regs.rdi, rsp := s.regs.rsp + 8} ∧
    ambient t = ambient s

def LinuxExpected : Prop := Baseline.Equal (registered .linux).Requirements
def WindowsExpected : Prop := Baseline.Equal (registered .windows).Requirements
def MacosExpected : Prop := Baseline.Equal (registered .macos).Requirements

end Quic.Vlen.X86_64
