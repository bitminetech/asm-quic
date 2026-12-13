import Expected.QuicConnFindODCIDContract
import X86.Semantics

namespace Quic.ConnFindODCID.X86_64

open X86 Quic.Put24.Contract Registered

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

def rows : List (Nat × List UInt8 × Instr) :=
  [(0, [0x49, 0x83, 0x38, 0x20], ⟨.bin .cmp .q (.mem {base := some .r8}) (.imm 32), 4⟩),
   (4, [0x0f, 0x82, 0xb0, 0x00, 0x00, 0x00], ⟨.jcc .b 176, 6⟩),
   (10, [0x48, 0x8b, 0x07], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi}), 3⟩),
   (13, [0x48, 0x83, 0xf8, 0x14], ⟨.bin .cmp .q (.reg .rax) (.imm 20), 4⟩),
   (17, [0x0f, 0x87, 0xa9, 0x00, 0x00, 0x00], ⟨.jcc .a 169, 6⟩),
   (23, [0x4c, 0x8b, 0x81, 0x98, 0x03, 0x00, 0x00], ⟨.mov .q (.reg .r8) (.mem {base := some .rcx, disp := 920}), 7⟩),
   (30, [0x4c, 0x8b, 0x91, 0x90, 0x03, 0x00, 0x00], ⟨.mov .q (.reg .r10) (.mem {base := some .rcx, disp := 912}), 7⟩),
   (37, [0x49, 0x01, 0xca], ⟨.bin .add .q (.reg .r10) (.reg .rcx), 3⟩),
   (40, [0x48, 0x8b, 0x36], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩),
   (43, [0x4d, 0x85, 0xc0], ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩),
   (46, [0x0f, 0x84, 0x8c, 0x00, 0x00, 0x00], ⟨.jcc .e 140, 6⟩),
   (52, [0x41, 0x83, 0x7a, 0x04, 0x00], ⟨.bin .cmp .d (.mem {base := some .r10, disp := 4}) (.imm 0), 5⟩),
   (57, [0x74, 0x70], ⟨.jcc .e 112, 2⟩),
   (59, [0x49, 0x83, 0x7a, 0x10, 0x00], ⟨.bin .cmp .q (.mem {base := some .r10, disp := 16}) (.imm 0), 5⟩),
   (64, [0x74, 0x69], ⟨.jcc .e 105, 2⟩),
   (66, [0x49, 0x83, 0x7a, 0x08, 0x01], ⟨.bin .cmp .q (.mem {base := some .r10, disp := 8}) (.imm 1), 5⟩),
   (71, [0x75, 0x62], ⟨.jcc .ne 98, 2⟩),
   (73, [0x49, 0x39, 0x72, 0x20], ⟨.bin .cmp .q (.mem {base := some .r10, disp := 32}) (.reg .rsi), 4⟩),
   (77, [0x75, 0x5c], ⟨.jcc .ne 92, 2⟩),
   (79, [0x49, 0x39, 0x82, 0xe8, 0x00, 0x00, 0x00], ⟨.bin .cmp .q (.mem {base := some .r10, disp := 232}) (.reg .rax), 7⟩),
   (86, [0x75, 0x53], ⟨.jcc .ne 83, 2⟩),
   (88, [0x4c, 0x8b, 0x5f, 0x08], ⟨.mov .q (.reg .r11) (.mem {base := some .rdi, disp := 8}), 4⟩),
   (92, [0x4d, 0x39, 0x9a, 0xf0, 0x00, 0x00, 0x00], ⟨.bin .cmp .q (.mem {base := some .r10, disp := 240}) (.reg .r11), 7⟩),
   (99, [0x75, 0x46], ⟨.jcc .ne 70, 2⟩),
   (101, [0x4c, 0x8b, 0x5f, 0x10], ⟨.mov .q (.reg .r11) (.mem {base := some .rdi, disp := 16}), 4⟩),
   (105, [0x4d, 0x39, 0x9a, 0xf8, 0x00, 0x00, 0x00], ⟨.bin .cmp .q (.mem {base := some .r10, disp := 248}) (.reg .r11), 7⟩),
   (112, [0x75, 0x39], ⟨.jcc .ne 57, 2⟩),
   (114, [0x4c, 0x8b, 0x5f, 0x18], ⟨.mov .q (.reg .r11) (.mem {base := some .rdi, disp := 24}), 4⟩),
   (118, [0x4d, 0x39, 0x9a, 0x00, 0x01, 0x00, 0x00], ⟨.bin .cmp .q (.mem {base := some .r10, disp := 256}) (.reg .r11), 7⟩),
   (125, [0x75, 0x2c], ⟨.jcc .ne 44, 2⟩),
   (127, [0x4c, 0x8b, 0x1a], ⟨.mov .q (.reg .r11) (.mem {base := some .rdx}), 3⟩),
   (130, [0x4d, 0x39, 0x5a, 0x28], ⟨.bin .cmp .q (.mem {base := some .r10, disp := 40}) (.reg .r11), 4⟩),
   (134, [0x75, 0x23], ⟨.jcc .ne 35, 2⟩),
   (136, [0x4c, 0x8b, 0x5a, 0x08], ⟨.mov .q (.reg .r11) (.mem {base := some .rdx, disp := 8}), 4⟩),
   (140, [0x4d, 0x39, 0x5a, 0x30], ⟨.bin .cmp .q (.mem {base := some .r10, disp := 48}) (.reg .r11), 4⟩),
   (144, [0x75, 0x19], ⟨.jcc .ne 25, 2⟩),
   (146, [0x4c, 0x8b, 0x5a, 0x10], ⟨.mov .q (.reg .r11) (.mem {base := some .rdx, disp := 16}), 4⟩),
   (150, [0x4d, 0x39, 0x5a, 0x38], ⟨.bin .cmp .q (.mem {base := some .r10, disp := 56}) (.reg .r11), 4⟩),
   (154, [0x75, 0x0f], ⟨.jcc .ne 15, 2⟩),
   (156, [0x4c, 0x8b, 0x5a, 0x18], ⟨.mov .q (.reg .r11) (.mem {base := some .rdx, disp := 24}), 4⟩),
   (160, [0x4d, 0x39, 0x5a, 0x40], ⟨.bin .cmp .q (.mem {base := some .r10, disp := 64}) (.reg .r11), 4⟩),
   (164, [0x75, 0x05], ⟨.jcc .ne 5, 2⟩),
   (166, [0x49, 0x29, 0xca], ⟨.bin .sub .q (.reg .r10) (.reg .rcx), 3⟩),
   (169, [0xeb, 0x18], ⟨.jmp (.rel 24), 2⟩),
   (171, [0x49, 0x81, 0xc2, 0xd8, 0x09, 0x00, 0x00], ⟨.bin .add .q (.reg .r10) (.imm 2520), 7⟩),
   (178, [0x49, 0xff, 0xc8], ⟨.un .dec .q (.reg .r8), 3⟩),
   (181, [0xe9, 0x71, 0xff, 0xff, 0xff], ⟨.jmp (.rel (-143)), 5⟩),
   (186, [0xb8, 0x01, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
   (191, [0xc3], ⟨.ret, 1⟩),
   (192, [0x45, 0x31, 0xd2], ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩),
   (195, [0x4d, 0x89, 0x11], ⟨.mov .q (.mem {base := some .r9}) (.reg .r10), 3⟩),
   (198, [0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   (200, [0xc3], ⟨.ret, 1⟩)]

def fetch (base : Word) (s : Cpu) : Option Instr := do
  let (_, bytes, op) ← rows.find? fun row => row.1 == (s.rip - base).toNat
  let loaded := (List.range bytes.length).map fun i =>
    UInt8.ofBitVec (s.mem.read (s.rip + BitVec.ofNat 64 i))
  if loaded = bytes then some op else none

def observe (s : Cpu) (i : Instr) : List Event :=
  let next := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .mov width _ (.mem ea) | .bin .cmp width _ (.mem ea) | .bin .cmp width (.mem ea) _ =>
    [⟨.read,ea.addr s next,width.bytes⟩]
  | .mov width (.mem ea) _ => [⟨.write,ea.addr s next,width.bytes⟩]
  | .ret => [⟨.read,s.regs.rsp,8⟩]
  | _ => []

def buffers (s : Cpu) : Buffers :=
  ⟨s.regs.rdi,s.regs.rsi,s.regs.rdx,s.regs.rcx,s.regs.r8,s.regs.r9⟩

def reader : Read Mem := ⟨Mem.read⟩

structure Invocation where
  cpu : Cpu
  extents : Extents

def key {os : OS} (load : Load os.profile) (s : Invocation) : Registered.Public :=
  ⟨load.actualEntry,buffers s.cpu,s.cpu.regs.rsp,load.actualCall + 5,
    reader.path s.cpu.mem (buffers s.cpu)⟩

structure Entry (os : OS) (load : Load os.profile) (s : Invocation) where
  readable : Word → Prop
  writable : Word → Prop
  executable : Word → Prop
  running : s.cpu.ms = none
  code : ∀ i : Fin (image os.profile).length,
    s.cpu.mem.read (load.actualEntry + BitVec.ofNat 64 i.val) = (image os.profile)[i].toBitVec
  pc : s.cpu.rip = load.actualEntry
  layout : Layout reader s.cpu.mem (buffers s.cpu) s.extents
      ⟨load.actualEntry,(image os.profile).length⟩ ⟨s.cpu.regs.rsp,8⟩
  link : s.cpu.mem.readSize .q s.cpu.regs.rsp = load.actualCall + 5
  returnCanonical : canonical (load.actualCall + 5) = true
  returnSeparate : ∀ i, i < (image os.profile).length →
    load.actualCall + 5 ≠ load.actualEntry + BitVec.ofNat 64 i
  stackAligned : s.cpu.regs.rsp.toNat % 16 = 8
  directionClear : s.cpu.flags.df = false
  inputReadable : ∀ reg ∈ (buffers s.cpu).inputRegions s.extents ++ [⟨s.cpu.regs.rsp,8⟩],
    ∀ i, i < reg.size →
      readable (reg.base + BitVec.ofNat 64 i) ∧ canonical (reg.base + BitVec.ofNat 64 i) = true
  outputWritable : ∀ i, i < 8 →
    writable ((buffers s.cpu).output + BitVec.ofNat 64 i) ∧
      canonical ((buffers s.cpu).output + BitVec.ofNat 64 i) = true
  codeExecutable : ∀ i, i < (image os.profile).length →
    executable (load.actualEntry + BitVec.ofNat 64 i) ∧
      canonical (load.actualEntry + BitVec.ofNat 64 i) = true
  linked : Linked os.profile load s.cpu.mem.read
    (fun a n => ∀ i, i < n → executable (a + BitVec.ofNat 64 i))

inductive Fetched (base target : Word) : Cpu → Trace → Cpu → Prop where
  | done (s : Cpu) (pc : s.rip = target) : Fetched base target s ⟨[],[]⟩ s
  | next {s t : Cpu} {i : Instr} {events : Trace}
      (running : s.ms = none) (notReturn : s.rip ≠ target)
      (loaded : fetch base s = some i)
      (remaining : Fetched base target (step i s) events t) :
      Fetched base target s ⟨⟨.fetch,s.rip,i.len⟩ :: events.fetches, observe s i ++ events.data⟩ t

def nonvolatile (s : Cpu) := (s.regs.rbx,s.regs.rbp,s.regs.r12,s.regs.r13,s.regs.r14,s.regs.r15)
def ambient (s : Cpu) := (s.fsBase,s.gsBase,s.xmm,s.mxcsr,s.mmx,s.flags.df)

def registered (os : OS) : Machine os.profile where
  State := Invocation
  Memory := Mem
  admitted := fun load s => Nonempty (Entry os load s)
  publicView := key
  inputExtents := Invocation.extents
  completed := fun load s tr t =>
    t.extents = s.extents ∧ Fetched load.actualEntry (load.actualCall + 5) s.cpu tr t.cpu
  memory := fun s => s.cpu.mem
  answer := fun s => reader.answer s.cpu.mem (buffers s.cpu)
  store := fun s => s.cpu.mem.writeSize .q (buffers s.cpu).output
  outputByte := fun s t i => some (t.cpu.mem.read ((buffers s.cpu).output + BitVec.ofNat 64 i))
  frame := fun s t => ∀ a, (∀ i, i < 8 → a ≠ (buffers s.cpu).output + BitVec.ofNat 64 i) →
    t.cpu.mem.read a = s.cpu.mem.read a
  status := fun s => some s.cpu.regs.rax
  returned := fun load s t =>
    t.cpu.rip = load.actualCall + 5 ∧ t.cpu.regs.rsp = s.cpu.regs.rsp + 8 ∧ t.cpu.ms = none ∧
    nonvolatile t.cpu = nonvolatile s.cpu ∧ ambient t.cpu = ambient s.cpu

def LinuxExpected : Prop := Quic.Baseline.Equal (registered .linux).Requirements
def WindowsExpected : Prop := Quic.Baseline.Equal (registered .windows).Requirements
def MacosExpected : Prop := Quic.Baseline.Equal (registered .macos).Requirements

end Quic.ConnFindODCID.X86_64
