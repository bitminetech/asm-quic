import Expected.QuicConnFindContract
import X86.Semantics

namespace Quic.ConnFind.X86_64

open X86 Quic.Baseline Quic.Put24.Contract Registered

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

def rows : List (Nat × List UInt8 × Instr) :=
  [(0, [0x48,0x83,0x3e,0x08], ⟨.bin .cmp .q (.mem {base := some .rsi}) (.imm 8), 4⟩),
   (4, [0x75,0x38], ⟨.jcc .ne 56, 2⟩),
   (6, [0x4c,0x8b,0x07], ⟨.mov .q (.reg .r8) (.mem {base := some .rdi}), 3⟩),
   (9, [0x41,0x0f,0xb7,0xc0], ⟨.movx .zero .d .w .rax (.reg .r8), 4⟩),
   (13, [0x48,0x3b,0x82,0x98,0x03,0x00,0x00],
     ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rdx, disp := 920}), 7⟩),
   (20, [0x73,0x28], ⟨.jcc .ae 40, 2⟩),
   (22, [0x48,0x69,0xc0,0xd8,0x09,0x00,0x00],
     ⟨.imulr .q .rax (.reg .rax) (some 2520), 7⟩),
   (29, [0x48,0x03,0x82,0x90,0x03,0x00,0x00],
     ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdx, disp := 912}), 7⟩),
   (36, [0x4c,0x8d,0x0c,0x02],
     ⟨.lea .q .r9 {base := some .rdx, index := some .rax}, 4⟩),
   (40, [0x41,0x83,0x79,0x04,0x00],
     ⟨.bin .cmp .d (.mem {base := some .r9, disp := 4}) (.imm 0), 5⟩),
   (45, [0x74,0x0f], ⟨.jcc .e 15, 2⟩),
   (47, [0x4d,0x3b,0x41,0x60],
     ⟨.bin .cmp .q (.reg .r8) (.mem {base := some .r9, disp := 96}), 4⟩),
   (51, [0x75,0x09], ⟨.jcc .ne 9, 2⟩),
   (53, [0x49,0x83,0x79,0x08,0x05],
     ⟨.bin .cmp .q (.mem {base := some .r9, disp := 8}) (.imm 5), 5⟩),
   (58, [0x74,0x02], ⟨.jcc .e 2, 2⟩),
   (60, [0xeb,0x02], ⟨.jmp (.rel 2), 2⟩),
   (62, [0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   (64, [0x48,0x89,0x01], ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax), 3⟩),
   (67, [0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   (69, [0xc3], ⟨.ret, 1⟩)]

def memoryImage (base : Word) (m : Mem) : List UInt8 :=
  (List.range 70).map fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i))

/-- Decode only the pinned encodings, testing the actual bytes at the program counter. -/
def fetch (base : Word) (s : Cpu) : Option Instr := do
  let (_, bytes, op) ← rows.find? fun row => row.1 == (s.rip - base).toNat
  let actual := (List.range bytes.length).map fun i => UInt8.ofBitVec (s.mem.read (s.rip + BitVec.ofNat 64 i))
  if actual = bytes then some op else none

def observe (s : Cpu) (i : Instr) : Registered.TraceEvent :=
  let next := s.rip + BitVec.ofNat 64 i.len
  (s.rip,
    match i.op with
    | .mov width _ (.mem ea) | .bin .cmp width _ (.mem ea)
    | .bin .cmp width (.mem ea) _ | .bin .add width _ (.mem ea) =>
      some (ea.addr s next, width.bytes)
    | .ret => some (s.regs.rsp, 8)
    | _ => none,
    match i.op with
    | .mov width (.mem ea) _ => some (ea.addr s next, width.bytes)
    | _ => none)

def input (s : Cpu) : Inputs :=
  let length := s.mem.readSize .q s.regs.rsi
  let count := s.mem.readSize .q (s.regs.rdx + 920)
  let table := s.mem.readSize .q (s.regs.rdx + 912)
  ⟨length, if length = 8 then s.mem.readSize .q s.regs.rdi else 0, table, count, fun index =>
    if index < count.toNat then
      let slot := s.regs.rdx + BitVec.ofNat 64 (ConnAt.slotOffset table.toNat index)
      ⟨(s.mem.readSize .d (slot + 4)).setWidth 32,
        cidBytes (s.mem.readSize .q (slot + 96)), s.mem.readSize .q (slot + 8)⟩
    else ⟨0, cidBytes 0, 0⟩⟩

def size (s : Cpu) := (s.mem.readSize .q s.regs.rdx).toNat
def key {os : OS} (load : Load os.profile) (s : Cpu) : Registered.Public :=
  publicView load.actualEntry s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rcx s.regs.rsp
    (load.actualCall + 5) (size s) (input s)

structure Entry (os : OS) (load : Load os.profile) (s : Cpu) where
  readable : Word → Prop
  writable : Word → Prop
  executable : Word → Prop
  running : s.ms = none
  code : memoryImage load.actualEntry s.mem = image os.profile
  pc : s.rip = load.actualEntry
  layout : Layout os.profile (key load s)
  link : s.mem.readSize .q s.regs.rsp = load.actualCall + 5
  returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnSeparate : ∀ i, i < 70 → load.actualCall + 5 ≠ load.actualEntry + BitVec.ofNat 64 i
  stackAligned : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  tablePosition : (input s).table.toNat = ConnAt.tableOffset
  nodeReadable : ∀ i, i < size s → readable (s.regs.rdx + BitVec.ofNat 64 i)
  nodeCanonical : ∀ i, i < size s → canonical (s.regs.rdx + BitVec.ofNat 64 i) = true
  lengthReadable : ∀ i, i < 8 → readable (s.regs.rsi + BitVec.ofNat 64 i)
  lengthCanonical : ∀ i, i < 8 → canonical (s.regs.rsi + BitVec.ofNat 64 i) = true
  cidReadable : (input s).length = 8 → ∀ i, i < 8 → readable (s.regs.rdi + BitVec.ofNat 64 i)
  cidCanonical : (input s).length = 8 → ∀ i, i < 8 → canonical (s.regs.rdi + BitVec.ofNat 64 i) = true
  outputWritable : ∀ i, i < 8 → writable (s.regs.rcx + BitVec.ofNat 64 i)
  outputCanonical : ∀ i, i < 8 → canonical (s.regs.rcx + BitVec.ofNat 64 i) = true
  stackReadable : ∀ i, i < 8 → readable (s.regs.rsp + BitVec.ofNat 64 i)
  stackCanonical : ∀ i, i < 8 → canonical (s.regs.rsp + BitVec.ofNat 64 i) = true
  codeExecutable : ∀ i, i < 70 → executable (load.actualEntry + BitVec.ofNat 64 i)
  codeCanonical : ∀ i, i < 70 → canonical (load.actualEntry + BitVec.ofNat 64 i) = true
  linked : LinkedCall os.profile load s.mem.read
    (fun a n => ∀ i, i < n → executable (a + BitVec.ofNat 64 i)) s.regs.rcx

inductive Fetched (base target : Word) : Cpu → List Registered.TraceEvent → Cpu → Prop where
  | done (s : Cpu) (pc : s.rip = target) : Fetched base target s [] s
  | next {s t : Cpu} {instruction : Instr} {events : List Registered.TraceEvent}
      (running : s.ms = none) (notReturn : s.rip ≠ target)
      (loaded : fetch base s = some instruction)
      (tail : Fetched base target (step instruction s) events t) :
      Fetched base target s (observe s instruction :: events) t

def nonvolatile (s : Cpu) := (s.regs.rbx, s.regs.rbp, s.regs.r12, s.regs.r13, s.regs.r14, s.regs.r15)
def ambient (s : Cpu) := (s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx, s.flags.df)

def registered (os : OS) : Machine os.profile where
  State := Cpu
  Memory := Mem
  admitted := fun load s => Nonempty (Entry os load s)
  publicKey := key
  fetched := fun load => Fetched load.actualEntry (load.actualCall + 5)
  input := input
  memory := Cpu.mem
  writeOutput := fun s => s.mem.writeSize .q s.regs.rcx
  outputBytes := fun s t i => some (t.mem.read (s.regs.rcx + BitVec.ofNat 64 i))
  frame := fun s t => ∀ a, (∀ i, i < 8 → a ≠ s.regs.rcx + BitVec.ofNat 64 i) →
    t.mem.read a = s.mem.read a
  status := fun s => some s.regs.rax
  returned := fun load s t => t.rip = load.actualCall + 5 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
    t.ms = none ∧ nonvolatile t = nonvolatile s ∧ ambient t = ambient s

def LinuxExpected : Prop := Equal (registered .linux).Requirements
def WindowsExpected : Prop := Equal (registered .windows).Requirements
def MacosExpected : Prop := Equal (registered .macos).Requirements

end Quic.ConnFind.X86_64
