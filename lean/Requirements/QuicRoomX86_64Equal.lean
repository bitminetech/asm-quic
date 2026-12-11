import Expected.QuicRoomContract
import Models.QuicRoomX86_64

namespace Quic.Room.X86_64

open X86 Quic.Baseline Quic.Put24.Contract Registered

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

def size (s : Cpu) := s.mem.readSize .q s.regs.rdi
def count (s : Cpu) := s.mem.readSize .q (s.regs.rdi + 16)
def reserve (s : Cpu) := s.mem.readSize .q s.regs.rsi

structure Entry (os : OS) (load : Load os.profile) (s : Cpu) where
  readable : Val → Prop
  writable : Val → Prop
  executable : Val → Prop
  running : s.ms = none
  code : memoryImage load.actualEntry s.mem = byteImage
  ip : s.rip = load.actualEntry
  header : 24 ≤ (size s).toNat
  packed : (count s).toNat ≤ (size s).toNat - 24
  offset : s.mem.readSize .q (s.regs.rdi + 8) = 24
  link : s.mem.readSize .q s.regs.rsp = load.actualCall + 5
  canonicalReturn : canonical (s.mem.readSize .q s.regs.rsp) = true
  actionsAligned : s.regs.rdi.toNat % 8 = 0
  reserveAligned : s.regs.rsi.toNat % 8 = 0
  outputAligned : s.regs.rdx.toNat % 8 = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  actionsExtent : (Region.mk s.regs.rdi 24).Valid
  reserveExtent : (Region.mk s.regs.rsi 8).Valid
  outputExtent : (Region.mk s.regs.rdx 8).Valid
  stackExtent : (Region.mk s.regs.rsp 8).Valid
  codeExtent : (Region.mk load.actualEntry byteImage.length).Valid
  actionsReadable : ∀ i, i < 24 → readable (s.regs.rdi + BitVec.ofNat 64 i)
  reserveReadable : ∀ i, i < 8 → readable (s.regs.rsi + BitVec.ofNat 64 i)
  outputWritable : ∀ i, i < 8 → writable (s.regs.rdx + BitVec.ofNat 64 i)
  stackReadable : ∀ i, i < 8 → readable (s.regs.rsp + BitVec.ofNat 64 i)
  codeExecutable : ∀ i, i < byteImage.length → executable (load.actualEntry + BitVec.ofNat 64 i)
  outputActions : (Region.mk s.regs.rdx 8).Disjoint ⟨s.regs.rdi, 24⟩
  outputReserve : (Region.mk s.regs.rdx 8).Disjoint ⟨s.regs.rsi, 8⟩
  outputStack : ∀ i j, i < 8 → j < 8 →
    s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j
  outputCode : ∀ i j, i < byteImage.length → j < 8 →
    load.actualEntry + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j
  outputCaller : (Region.mk s.regs.rdx 8).Disjoint ⟨load.actualCall, 9⟩

def nonvolatile (s : Cpu) := (s.regs.rbx, s.regs.rbp, s.regs.r12, s.regs.r13, s.regs.r14, s.regs.r15)
def ambient (s : Cpu) := (s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx, s.flags.df)

def registered (os : OS) : Machine os.profile where
  State := Cpu
  Memory := Mem
  image := byteImage
  admitted := fun load s => Nonempty (Entry os load s)
  publicKey := fun load s =>
    ⟨load.actualEntry, s.regs.rdi, s.regs.rsi, s.regs.rdx, s.regs.rsp, load.actualCall + 5⟩
  fetched := fun load s events t => runFetched load.actualEntry s 9 = some t ∧ events = trace s
  fetches := fun _ events =>
    (events.zip instructions).map fun (event, inst) => ⟨.fetch, event.1, inst.len⟩
  size := size
  count := count
  reserve := reserve
  memory := Cpu.mem
  store := fun s => s.mem.writeSize .q s.regs.rdx
  outputByte := fun s t i => some (t.mem.read (s.regs.rdx + BitVec.ofNat 64 i))
  status := fun s => some s.regs.rax
  returned := fun load s t => t.rip = load.actualCall + 5 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
    t.ms = none ∧ nonvolatile t = nonvolatile s ∧ ambient t = ambient s

def LinuxExpected : Prop := Equal (registered .linux).Requirements
def WindowsExpected : Prop := Equal (registered .windows).Requirements
def MacosExpected : Prop := Equal (registered .macos).Requirements

end Quic.Room.X86_64
