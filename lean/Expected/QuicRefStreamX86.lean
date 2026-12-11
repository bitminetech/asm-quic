import Expected.QuicRefStreamContract
import X86.Semantics

namespace Quic.RefStream.X86_64

open X86 Quic.Baseline Quic.Put24.Contract Registered

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

def refOffset (s : Cpu) := s.mem.readSize .q s.regs.rsi
def refAddr (s : Cpu) := s.regs.rdi + refOffset s
def table (s : Cpu) := s.mem.readSize .q (s.regs.rdi + 928)
def count (s : Cpu) := s.mem.readSize .q (s.regs.rdi + 936)
def index (s : Cpu) : BitVec 32 := (s.mem.readSize .d (refAddr s + 4)).setWidth 32
def slotAddr (s : Cpu) := s.regs.rdi + selected (table s) (index s)
def stateSize (s : Cpu) := (s.mem.readSize .q s.regs.rdi).toNat

def input (s : Cpu) : Input :=
  ⟨refOffset s, table s, count s, index s, (s.mem.readSize .d (slotAddr s + 4)).setWidth 32,
    (s.mem.readSize .w (slotAddr s)).setWidth 16, (s.mem.readSize .w (refAddr s + 2)).setWidth 16⟩

def memoryImage (base : Val) (m : Mem) : List UInt8 :=
  (List.range 63).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))

/-- Scoped decode of the exact encodings in the linked image. -/
def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x0e :: _ => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩
  | 0x48 :: 0x01 :: 0xf9 :: _ => some ⟨.bin .add .q (.reg .rcx) (.reg .rdi), 3⟩
  | 0x44 :: 0x8b :: 0x41 :: 0x04 :: _ => some ⟨.mov .d (.reg .r8) (.mem {base := some .rcx, disp := 4}), 4⟩
  | 0x4c :: 0x3b :: 0x87 :: 0xa8 :: 0x03 :: 0x00 :: 0x00 :: _ =>
      some ⟨.bin .cmp .q (.reg .r8) (.mem {base := some .rdi, disp := 936}), 7⟩
  | 0x73 :: 0x23 :: _ => some ⟨.jcc .ae 35, 2⟩
  | 0x4d :: 0x69 :: 0xc8 :: 0x60 :: 0x01 :: 0x00 :: 0x00 :: _ =>
      some ⟨.imulr .q .r9 (.reg .r8) (some 352), 7⟩
  | 0x4c :: 0x03 :: 0x8f :: 0xa0 :: 0x03 :: 0x00 :: 0x00 :: _ =>
      some ⟨.bin .add .q (.reg .r9) (.mem {base := some .rdi, disp := 928}), 7⟩
  | 0x4e :: 0x8d :: 0x04 :: 0x0f :: _ =>
      some ⟨.lea .q .r8 {base := some .rdi, index := some .r9}, 4⟩
  | 0x41 :: 0x83 :: 0x78 :: 0x04 :: 0x00 :: _ =>
      some ⟨.bin .cmp .d (.mem {base := some .r8, disp := 4}) (.imm 0), 5⟩
  | 0x74 :: 0x0a :: _ => some ⟨.jcc .e 10, 2⟩
  | 0x41 :: 0x0f :: 0xb7 :: 0x00 :: _ =>
      some ⟨.movx .zero .d .w .rax (.mem {base := some .r8}), 4⟩
  | 0x66 :: 0x3b :: 0x41 :: 0x02 :: _ =>
      some ⟨.bin .cmp .w (.reg .rax) (.mem {base := some .rcx, disp := 2}), 4⟩
  | 0x74 :: 0x03 :: _ => some ⟨.jcc .e 3, 2⟩
  | 0x45 :: 0x31 :: 0xc9 :: _ => some ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩
  | 0x4c :: 0x89 :: 0x0a :: _ => some ⟨.mov .q (.mem {base := some .rdx}) (.reg .r9), 3⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def fetch (base : Val) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop ((s.rip - base).toNat))

def observe (s : Cpu) (i : Instr) : TraceEvent :=
  let next := s.rip + BitVec.ofNat 64 i.len
  (s.rip,
    match i.op with
    | .mov width _ (.mem ea) => some (ea.addr s next, width.bytes)
    | .bin _ width _ (.mem ea) => some (ea.addr s next, width.bytes)
    | .bin .cmp width (.mem ea) _ => some (ea.addr s next, width.bytes)
    | .movx _ _ width _ (.mem ea) => some (ea.addr s next, width.bytes)
    | .ret => some (s.regs.rsp, 8)
    | _ => none,
    match i.op with
    | .mov width (.mem ea) _ => some (ea.addr s next, width.bytes)
    | _ => none)

inductive Fetched (base : Val) : Cpu → List TraceEvent → Cpu → Prop where
  | done (s : Cpu) : Fetched base s [] s
  | next {s t : Cpu} {instruction : Instr} {events : List TraceEvent}
      (running : s.ms = none) (loaded : fetch base s = some instruction)
      (tail : Fetched base (step instruction s) events t) :
      Fetched base s (observe s instruction :: events) t

structure Entry (os : OS) (load : Load os.profile) (s : Cpu) where
  readable : Val → Prop
  writable : Val → Prop
  executable : Val → Prop
  running : s.ms = none
  code : memoryImage load.actualEntry s.mem = image os.profile
  pc : s.rip = load.actualEntry
  layout : ∃ layout : Layout s.regs.rdi (refOffset s) (table s) (count s),
    layout.stateSize = stateSize s
  outputState : (Region.mk s.regs.rdx 8).Disjoint ⟨s.regs.rdi, stateSize s⟩
  canonicalFailure : canonical (load.actualEntry + 54) = true
  canonicalSuccess : canonical (load.actualEntry + 57) = true
  link : s.mem.readSize .q s.regs.rsp = load.actualCall + 5
  canonicalReturn : canonical (s.mem.readSize .q s.regs.rsp) = true
  inputAligned : s.regs.rdi.toNat % 8 = 0
  indexAligned : s.regs.rsi.toNat % 8 = 0
  outputAligned : s.regs.rdx.toNat % 8 = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  inputExtent : (Region.mk s.regs.rdi 8).Valid
  indexExtent : (Region.mk s.regs.rsi 8).Valid
  outputExtent : (Region.mk s.regs.rdx 8).Valid
  stackExtent : (Region.mk s.regs.rsp 8).Valid
  codeExtent : (Region.mk load.actualEntry 63).Valid
  stateReadable : ∀ i, i < stateSize s → readable (s.regs.rdi + BitVec.ofNat 64 i)
  indexReadable : ∀ i, i < 8 → readable (s.regs.rsi + BitVec.ofNat 64 i)
  outputWritable : ∀ i, i < 8 → writable (s.regs.rdx + BitVec.ofNat 64 i)
  stackReadable : ∀ i, i < 8 → readable (s.regs.rsp + BitVec.ofNat 64 i)
  codeExecutable : ∀ i, i < 63 → executable (load.actualEntry + BitVec.ofNat 64 i)
  outputIndex : (Region.mk s.regs.rdx 8).Disjoint ⟨s.regs.rsi, 8⟩
  outputStack : ∀ i j, i < 8 → j < 8 →
    s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j
  outputCode : ∀ i j, i < 63 → j < 8 →
    load.actualEntry + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j
  linked : Linked os.profile load s.mem.read

def steps : Path → Nat
  | .outOfTable => 9
  | .unused => 14
  | .stale => 17
  | .live => 16

def nonvolatile (s : Cpu) := (s.regs.rbx, s.regs.rbp, s.regs.r12, s.regs.r13, s.regs.r14, s.regs.r15)
def ambient (s : Cpu) := (s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx, s.flags.df)

def registered (os : OS) : Machine os.profile where
  State := Cpu
  Memory := Mem
  admitted := fun load s => Nonempty (Entry os load s)
  publicKey := fun load s => ⟨load.actualEntry, s.regs.rdi, s.regs.rsi, s.regs.rdx, s.regs.rsp, load.actualCall + 5,
    refOffset s, (input s).slotOffset, (input s).path⟩
  fetched := fun load s events t => events.length = steps (input s).path ∧ Fetched load.actualEntry s events t
  stateSize := stateSize
  input := input
  memory := Cpu.mem
  store := fun s => s.mem.writeSize .q s.regs.rdx
  outputBytes := fun s t i => some (t.mem.read (s.regs.rdx + BitVec.ofNat 64 i))
  frame := fun s t => ∀ a, (∀ i, i < 8 → a ≠ s.regs.rdx + BitVec.ofNat 64 i) →
    t.mem.read a = s.mem.read a
  status := fun s => some s.regs.rax
  returned := fun load s t => t.rip = load.actualCall + 5 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
    t.ms = none ∧ nonvolatile t = nonvolatile s ∧ ambient t = ambient s

def LinuxExpected : Prop := Equal (registered .linux).Requirements
def WindowsExpected : Prop := Equal (registered .windows).Requirements
def MacosExpected : Prop := Equal (registered .macos).Requirements

end Quic.RefStream.X86_64
