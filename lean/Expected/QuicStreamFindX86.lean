import Expected.QuicStreamFindContract
import Models.QuicStreamFindX86

namespace Quic.StreamFind.X86_64

open X86 Quic.Baseline Quic.Put24.Contract Registered

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

structure Invocation where
  cpu : Cpu
  slots : List Slot
  count : Nat
  stateSize : Nat

def publicKey {os : OS} (load : Load os.profile) (s : Invocation) : Registered.Public :=
  ⟨load.actualEntry, load.actualCall + 5,
    ⟨s.cpu.regs.rdi, s.cpu.regs.rsi, s.cpu.regs.rdx, s.cpu.regs.rcx, s.cpu.regs.rsp⟩,
    s.cpu.mem.readSize .q (s.cpu.regs.rdi + 928), s.cpu.mem.readSize .q s.cpu.regs.rdx,
    s.slots, s.stateSize⟩

def logicalTable (s : Invocation) : Table :=
  let base := s.cpu.regs.rdi
  let table := s.cpu.mem.readSize .q (base + 928)
  { id := fun i => s.cpu.mem.readSize .q (base + StreamAt.result table i + 32)
    next := fun i => s.cpu.mem.readSize .q (base + StreamAt.result table i + 24) }

structure Entry (os : OS) (load : Load os.profile) (s : Invocation) where
  readable : Val → Prop
  writable : Val → Prop
  executable : Val → Prop
  code : imageInMemory load.actualEntry s.cpu.mem = image os.profile
  pc : s.cpu.rip = load.actualEntry
  running : s.cpu.ms = none
  valid : Valid (logicalTable s) s.count s.slots
  listHead : s.cpu.mem.readSize .q s.cpu.regs.rsi = head s.slots
  layout : ∀ i : Address, i.toNat < s.count →
    ∃ l : StreamAt.Layout (publicKey load s).table i,
      l.stateBase = s.cpu.regs.rdi ∧ l.stateSize = s.stateSize
  extents : Extents os.profile (publicKey load s)
  link : s.cpu.mem.readSize .q s.cpu.regs.rsp = load.actualCall + 5
  canonicalReturn : canonical (s.cpu.mem.readSize .q s.cpu.regs.rsp) = true
  canonicalBack : canonical (load.actualEntry + 13) = true
  canonicalExit : canonical (load.actualEntry + 45) = true
  stateAligned : s.cpu.regs.rdi.toNat % 8 = 0
  headAligned : s.cpu.regs.rsi.toNat % 8 = 0
  queryAligned : s.cpu.regs.rdx.toNat % 8 = 0
  outputAligned : s.cpu.regs.rcx.toNat % 8 = 0
  stackAligned : s.cpu.regs.rsp.toNat % 16 = 8
  directionClear : s.cpu.flags.df = false
  stateRead : ∀ i, i < s.stateSize → readable (s.cpu.regs.rdi + BitVec.ofNat 64 i)
  headRead : ∀ i, i < 8 → readable (s.cpu.regs.rsi + BitVec.ofNat 64 i)
  queryRead : ∀ i, i < 8 → readable (s.cpu.regs.rdx + BitVec.ofNat 64 i)
  outputWrite : ∀ i, i < 8 → writable (s.cpu.regs.rcx + BitVec.ofNat 64 i)
  stackRead : ∀ i, i < 8 → readable (s.cpu.regs.rsp + BitVec.ofNat 64 i)
  textExec : ∀ i, i < (image os.profile).length → executable (load.actualEntry + BitVec.ofNat 64 i)
  outputStack : ∀ i j, i < 8 → j < 8 →
    s.cpu.regs.rsp + BitVec.ofNat 64 i ≠ s.cpu.regs.rcx + BitVec.ofNat 64 j
  linked : LoadedCall os.profile load (load.actualCall + 5) s.cpu.mem.read
    (fun a n => ∀ i, i < n → executable (a + BitVec.ofNat 64 i))

def registered (os : OS) : Machine os.profile where
  State := Invocation
  Memory := Mem
  admitted := fun load s => Nonempty (Entry os load s)
  key := publicKey
  completed := fun load s events t =>
    ∃ fetched, Complete load.actualEntry (publicKey load s).continuation s.cpu fetched t.cpu ∧
      t = {s with cpu := t.cpu} ∧ events = ⟨fetched.map Prod.fst, reads fetched, writes fetched⟩
  memory := fun s => s.cpu.mem
  store := fun s => s.cpu.mem.writeSize .q s.cpu.regs.rcx
  outputBytes := fun s t i => some (t.cpu.mem.read (s.cpu.regs.rcx + BitVec.ofNat 64 i))
  frame := fun s t => ∀ a, (∀ i, i < 8 → a ≠ s.cpu.regs.rcx + BitVec.ofNat 64 i) →
    t.cpu.mem.read a = s.cpu.mem.read a
  status := fun s => some s.cpu.regs.rax
  returned := fun load s t =>
    t.cpu.rip = load.actualCall + 5 ∧ t.cpu.regs.rsp = s.cpu.regs.rsp + 8 ∧
    t.cpu.ms = none ∧ saved t.cpu = saved s.cpu ∧ ambient t.cpu = ambient s.cpu

def LinuxExpected : Prop := Equal (registered .linux).Requirements
def WindowsExpected : Prop := Equal (registered .windows).Requirements
def MacosExpected : Prop := Equal (registered .macos).Requirements

end Quic.StreamFind.X86_64
