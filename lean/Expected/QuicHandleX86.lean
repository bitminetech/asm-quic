import Expected.QuicHandleContract
import X86.Semantics

namespace Quic.Handle.X86_64

open X86 Quic.Baseline Quic.Put24.Contract Registered

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86


def generationPtr (s : Cpu) : Val := s.regs.rdi + s.mem.readSize .q s.regs.rcx

def input (s : Cpu) : Input :=
  ⟨s.mem.readSize .q s.regs.rsi, s.mem.readSize .q s.regs.rdx, s.mem.readSize .q s.regs.rcx,
    (s.mem.readSize .d (generationPtr s)).setWidth 32⟩

def memoryImage (base : Val) (m : Mem) : List UInt8 :=
  (List.range 57).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))

/-- Scoped decode of the externally checked encodings. -/
def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x01 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}), 3⟩
  | 0x49 :: 0x89 :: 0xc1 :: _ => some ⟨.mov .q (.reg .r9) (.reg .rax), 3⟩
  | 0x48 :: 0x2b :: 0x06 :: _ => some ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rsi}), 3⟩
  | 0x49 :: 0x01 :: 0xf9 :: _ => some ⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩
  | 0x45 :: 0x8b :: 0x09 :: _ => some ⟨.mov .d (.reg .r9) (.mem {base := some .r9}), 3⟩
  | 0x48 :: 0x81 :: 0x3a :: 0x60 :: 0x01 :: 0x00 :: 0x00 :: _ => some ⟨.bin .cmp .q (.mem {base := some .rdx}) (.imm 352), 7⟩
  | 0x74 :: 0x09 :: _ => some ⟨.jcc .e 9, 2⟩
  | 0x48 :: 0x69 :: 0xc0 :: 0x1b :: 0xa0 :: 0x01 :: 0x00 :: _ => some ⟨.imulr .q .rax (.reg .rax) (some 106523), 7⟩
  | 0xeb :: 0x07 :: _ => some ⟨.jmp (.rel 7), 2⟩
  | 0x48 :: 0x69 :: 0xc0 :: 0xe9 :: 0xa2 :: 0x0b :: 0x00 :: _ => some ⟨.imulr .q .rax (.reg .rax) (some 762601), 7⟩
  | 0x48 :: 0xc1 :: 0xe8 :: 0x1c :: _ => some ⟨.shift .shr .q (.reg .rax) (.imm8 28), 4⟩
  | 0x49 :: 0xc1 :: 0xe1 :: 0x20 :: _ => some ⟨.shift .shl .q (.reg .r9) (.imm8 32), 4⟩
  | 0x4c :: 0x09 :: 0xc8 :: _ => some ⟨.bin .or .q (.reg .rax) (.reg .r9), 3⟩
  | 0x49 :: 0x89 :: 0x00 :: _ => some ⟨.mov .q (.mem {base := some .r8}) (.reg .rax), 3⟩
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
    | .bin .sub width _ (.mem ea) | .bin .cmp width (.mem ea) _ =>
      some (ea.addr s next, width.bytes)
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
  layout : StateLayout (input s) s.regs.rdi s.regs.rsi s.regs.r8
  link : s.mem.readSize .q s.regs.rsp = load.actualCall + 5
  canonicalReturn : canonical (s.mem.readSize .q s.regs.rsp) = true
  tableAligned : s.regs.rsi.toNat % 8 = 0
  strideAligned : s.regs.rdx.toNat % 8 = 0
  slotAligned : s.regs.rcx.toNat % 8 = 0
  generationAligned : (generationPtr s).toNat % 8 = 0
  outputAligned : s.regs.r8.toNat % 8 = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  tableExtent : (Region.mk s.regs.rsi 8).Valid
  strideExtent : (Region.mk s.regs.rdx 8).Valid
  slotExtent : (Region.mk s.regs.rcx 8).Valid
  generationExtent : (Region.mk (generationPtr s) 4).Valid
  outputExtent : (Region.mk s.regs.r8 8).Valid
  stackExtent : (Region.mk s.regs.rsp 8).Valid
  codeExtent : (Region.mk load.actualEntry 57).Valid
  codeCanonical : ∀ i, i < 57 → canonical (load.actualEntry + BitVec.ofNat 64 i) = true
  tableReadable : ∀ i, i < 8 → readable (s.regs.rsi + BitVec.ofNat 64 i)
  strideReadable : ∀ i, i < 8 → readable (s.regs.rdx + BitVec.ofNat 64 i)
  slotReadable : ∀ i, i < 8 → readable (s.regs.rcx + BitVec.ofNat 64 i)
  generationReadable : ∀ i, i < 4 → readable (generationPtr s + BitVec.ofNat 64 i)
  outputWritable : ∀ i, i < 8 → writable (s.regs.r8 + BitVec.ofNat 64 i)
  stackReadable : ∀ i, i < 8 → readable (s.regs.rsp + BitVec.ofNat 64 i)
  codeExecutable : ∀ i, i < 57 → executable (load.actualEntry + BitVec.ofNat 64 i)
  outputTable : (Region.mk s.regs.r8 8).Disjoint ⟨s.regs.rsi, 8⟩
  outputStride : (Region.mk s.regs.r8 8).Disjoint ⟨s.regs.rdx, 8⟩
  outputSlot : (Region.mk s.regs.r8 8).Disjoint ⟨s.regs.rcx, 8⟩
  outputStack : ∀ i j, i < 8 → j < 8 →
    s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.r8 + BitVec.ofNat 64 j
  outputCode : ∀ i j, i < 57 → j < 8 →
    load.actualEntry + BitVec.ofNat 64 i ≠ s.regs.r8 + BitVec.ofNat 64 j
  linked : LinkedCall os.profile load s.mem.read
    (fun address n => ∀ i, i < n → executable (address + BitVec.ofNat 64 i))
    s.regs.rcx s.regs.rdx s.regs.r8 (s.regs.rsp + 8) ((input s).stride == 352)

def nonvolatile (s : Cpu) := (s.regs.rbx, s.regs.rbp, s.regs.r12, s.regs.r13, s.regs.r14, s.regs.r15)
def ambient (s : Cpu) := (s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx, s.flags.df)

def registered (os : OS) : Machine os.profile where
  State := Cpu
  Memory := Mem
  admitted := fun load s => Nonempty (Entry os load s)
  publicKey := fun load s => ⟨load.actualEntry, s.regs.rsi, s.regs.rdx, s.regs.rcx,
    generationPtr s, s.regs.r8, s.regs.rsp, load.actualCall + 5, (input s).stride == 352⟩
  fetched := fun load s events t => events.length = (if (input s).stride == 352 then 14 else 15) ∧
    Fetched load.actualEntry s events t
  input := input
  memory := Cpu.mem
  store := fun s => s.mem.writeSize .q s.regs.r8
  outputBytes := fun s t i => some (t.mem.read (s.regs.r8 + BitVec.ofNat 64 i))
  frame := fun s t => ∀ a, (∀ i, i < 8 → a ≠ s.regs.r8 + BitVec.ofNat 64 i) →
    t.mem.read a = s.mem.read a
  status := fun s => some s.regs.rax
  returned := fun load s t => t.rip = load.actualCall + 5 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
    t.ms = none ∧ nonvolatile t = nonvolatile s ∧ ambient t = ambient s

def LinuxExpected : Prop := Equal (registered .linux).Requirements
def WindowsExpected : Prop := Equal (registered .windows).Requirements
def MacosExpected : Prop := Equal (registered .macos).Requirements

end Quic.Handle.X86_64
