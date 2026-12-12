import X86.Semantics
import Expected.QuicRangesAddImages

namespace Quic.RangesAdd.X86_64

open X86 Quic.Baseline Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load Profile Access Event)
open Quic.CrxTouches.Registered (Obs)

def image : List UInt8 :=
  [0x4c, 0x8b, 0x4e, 0x10, 0x49, 0x83, 0xf9, 0x04, 0x74, 0x0a, 0x49, 0x83,
   0xf9, 0x06, 0x0f, 0x85, 0x0a, 0x01, 0x00, 0x00, 0x0f, 0xb6, 0x07, 0x4c,
   0x39, 0xc8, 0x0f, 0x87, 0xfe, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x56, 0x08,
   0x48, 0x8b, 0x36, 0x48, 0x39, 0xd6, 0x0f, 0x87, 0xee, 0x00, 0x00, 0x00,
   0x48, 0x8d, 0x4f, 0x08, 0x49, 0x89, 0xc0, 0x49, 0xc1, 0xe0, 0x04, 0x49,
   0x01, 0xc8, 0x4c, 0x39, 0xc1, 0x74, 0x47, 0x48, 0x39, 0x71, 0x08, 0x73,
   0x06, 0x48, 0x83, 0xc1, 0x10, 0xeb, 0xef, 0x4c, 0x8b, 0x11, 0x49, 0x39,
   0xd2, 0x77, 0x33, 0x49, 0x39, 0xf2, 0x49, 0x0f, 0x42, 0xf2, 0x4c, 0x8b,
   0x59, 0x08, 0x49, 0x39, 0xd3, 0x49, 0x0f, 0x47, 0xd3, 0x4c, 0x8d, 0x49,
   0x10, 0x4d, 0x39, 0xc1, 0x74, 0x71, 0x49, 0x39, 0x11, 0x77, 0x6c, 0x4d,
   0x8b, 0x59, 0x08, 0x49, 0x39, 0xd3, 0x49, 0x0f, 0x47, 0xd3, 0x49, 0x83,
   0xc1, 0x10, 0xff, 0xc8, 0xeb, 0xe3, 0x4c, 0x39, 0xc8, 0x74, 0x1f, 0xff,
   0xc0, 0x4d, 0x89, 0xc1, 0x49, 0x39, 0xc9, 0x74, 0x79, 0x4d, 0x8b, 0x51,
   0xf0, 0x4d, 0x8b, 0x59, 0xf8, 0x4d, 0x89, 0x11, 0x4d, 0x89, 0x59, 0x08,
   0x49, 0x83, 0xe9, 0x10, 0xeb, 0xe6, 0x49, 0x83, 0xf9, 0x04, 0x75, 0x70,
   0x4c, 0x39, 0xc1, 0x75, 0x04, 0x48, 0x83, 0xe9, 0x10, 0x4d, 0x8b, 0x50,
   0xf0, 0x49, 0x39, 0xf2, 0x49, 0x0f, 0x42, 0xf2, 0x4d, 0x8b, 0x58, 0xf8,
   0x49, 0x39, 0xd3, 0x49, 0x0f, 0x47, 0xd3, 0x48, 0x8d, 0x41, 0xf8, 0x48,
   0x29, 0xf8, 0x48, 0xc1, 0xe8, 0x04, 0xff, 0xc0, 0x4d, 0x89, 0xc1, 0x4c,
   0x8d, 0x51, 0x10, 0x4d, 0x39, 0xca, 0x74, 0x26, 0x4d, 0x39, 0xc2, 0x74,
   0x21, 0x4d, 0x39, 0xc1, 0x75, 0x04, 0x49, 0x83, 0xe9, 0x10, 0x4d, 0x8b,
   0x19, 0x4d, 0x89, 0x1a, 0x4d, 0x8b, 0x59, 0x08, 0x4d, 0x89, 0x5a, 0x08,
   0x49, 0x83, 0xc1, 0x10, 0x49, 0x83, 0xc2, 0x10, 0xeb, 0xda, 0x48, 0x89,
   0x31, 0x48, 0x89, 0x51, 0x08, 0x88, 0x07, 0x31, 0xc0, 0xc3, 0xb8, 0x02,
   0x00, 0x00, 0x00, 0xc3, 0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]

def offsets : List Nat :=
  [0, 4, 8, 10, 14, 20, 23, 26, 32, 36, 39, 42, 48, 52, 55, 59,
   62, 65, 67, 71, 73, 77, 79, 82, 85, 87, 90, 94, 98, 101, 105, 109,
   112, 114, 117, 119, 123, 126, 130, 134, 136, 138, 141, 143, 145, 148, 151, 153,
   157, 161, 164, 168, 172, 174, 178, 180, 183, 185, 189, 193, 196, 200, 204, 207,
   211, 215, 218, 222, 224, 227, 231, 234, 236, 239, 241, 244, 246, 250, 253, 256,
   260, 264, 268, 272, 274, 277, 281, 283, 285, 286, 291, 292, 297]

/-- Decode the forms present in the linked leaf, with their exact immediate bytes. -/
def decode : List UInt8 → Option Instr
  | 0x4c :: 0x8b :: 0x4e :: 0x10 :: _ => some ⟨.mov .q (.reg .r9) (.mem { base := some .rsi, disp := 16 }), 4⟩
  | 0x49 :: 0x83 :: 0xf9 :: 0x04 :: _ => some ⟨.bin .cmp .q (.reg .r9) (.imm 0x4), 4⟩
  | 0x74 :: 0x0a :: _ => some ⟨.jcc .e 10, 2⟩
  | 0x49 :: 0x83 :: 0xf9 :: 0x06 :: _ => some ⟨.bin .cmp .q (.reg .r9) (.imm 0x6), 4⟩
  | 0x0f :: 0x85 :: 0x0a :: 0x01 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .ne 266, 6⟩
  | 0x0f :: 0xb6 :: 0x07 :: _ => some ⟨.movx .zero .d .b .rax (.mem { base := some .rdi }), 3⟩
  | 0x4c :: 0x39 :: 0xc8 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.reg .r9), 3⟩
  | 0x0f :: 0x87 :: 0xfe :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .a 254, 6⟩
  | 0x48 :: 0x8b :: 0x56 :: 0x08 :: _ => some ⟨.mov .q (.reg .rdx) (.mem { base := some .rsi, disp := 8 }), 4⟩
  | 0x48 :: 0x8b :: 0x36 :: _ => some ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩
  | 0x48 :: 0x39 :: 0xd6 :: _ => some ⟨.bin .cmp .q (.reg .rsi) (.reg .rdx), 3⟩
  | 0x0f :: 0x87 :: 0xee :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .a 238, 6⟩
  | 0x48 :: 0x8d :: 0x4f :: 0x08 :: _ => some ⟨.lea .q .rcx { base := some .rdi, disp := 8 }, 4⟩
  | 0x49 :: 0x89 :: 0xc0 :: _ => some ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩
  | 0x49 :: 0xc1 :: 0xe0 :: 0x04 :: _ => some ⟨.shift .shl .q (.reg .r8) (.imm8 0x4), 4⟩
  | 0x49 :: 0x01 :: 0xc8 :: _ => some ⟨.bin .add .q (.reg .r8) (.reg .rcx), 3⟩
  | 0x4c :: 0x39 :: 0xc1 :: _ => some ⟨.bin .cmp .q (.reg .rcx) (.reg .r8), 3⟩
  | 0x74 :: 0x47 :: _ => some ⟨.jcc .e 71, 2⟩
  | 0x48 :: 0x39 :: 0x71 :: 0x08 :: _ => some ⟨.bin .cmp .q (.mem { base := some .rcx, disp := 8 }) (.reg .rsi), 4⟩
  | 0x73 :: 0x06 :: _ => some ⟨.jcc .ae 6, 2⟩
  | 0x48 :: 0x83 :: 0xc1 :: 0x10 :: _ => some ⟨.bin .add .q (.reg .rcx) (.imm 0x10), 4⟩
  | 0xeb :: 0xef :: _ => some ⟨.jmp (.rel (-17)), 2⟩
  | 0x4c :: 0x8b :: 0x11 :: _ => some ⟨.mov .q (.reg .r10) (.mem { base := some .rcx }), 3⟩
  | 0x49 :: 0x39 :: 0xd2 :: _ => some ⟨.bin .cmp .q (.reg .r10) (.reg .rdx), 3⟩
  | 0x77 :: 0x33 :: _ => some ⟨.jcc .a 51, 2⟩
  | 0x49 :: 0x39 :: 0xf2 :: _ => some ⟨.bin .cmp .q (.reg .r10) (.reg .rsi), 3⟩
  | 0x49 :: 0x0f :: 0x42 :: 0xf2 :: _ => some ⟨.cmov .b .q .rsi (.reg .r10), 4⟩
  | 0x4c :: 0x8b :: 0x59 :: 0x08 :: _ => some ⟨.mov .q (.reg .r11) (.mem { base := some .rcx, disp := 8 }), 4⟩
  | 0x49 :: 0x39 :: 0xd3 :: _ => some ⟨.bin .cmp .q (.reg .r11) (.reg .rdx), 3⟩
  | 0x49 :: 0x0f :: 0x47 :: 0xd3 :: _ => some ⟨.cmov .a .q .rdx (.reg .r11), 4⟩
  | 0x4c :: 0x8d :: 0x49 :: 0x10 :: _ => some ⟨.lea .q .r9 { base := some .rcx, disp := 16 }, 4⟩
  | 0x4d :: 0x39 :: 0xc1 :: _ => some ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩
  | 0x74 :: 0x71 :: _ => some ⟨.jcc .e 113, 2⟩
  | 0x49 :: 0x39 :: 0x11 :: _ => some ⟨.bin .cmp .q (.mem { base := some .r9 }) (.reg .rdx), 3⟩
  | 0x77 :: 0x6c :: _ => some ⟨.jcc .a 108, 2⟩
  | 0x4d :: 0x8b :: 0x59 :: 0x08 :: _ => some ⟨.mov .q (.reg .r11) (.mem { base := some .r9, disp := 8 }), 4⟩
  | 0x49 :: 0x83 :: 0xc1 :: 0x10 :: _ => some ⟨.bin .add .q (.reg .r9) (.imm 0x10), 4⟩
  | 0xff :: 0xc8 :: _ => some ⟨.un .dec .d (.reg .rax), 2⟩
  | 0xeb :: 0xe3 :: _ => some ⟨.jmp (.rel (-29)), 2⟩
  | 0x74 :: 0x1f :: _ => some ⟨.jcc .e 31, 2⟩
  | 0xff :: 0xc0 :: _ => some ⟨.un .inc .d (.reg .rax), 2⟩
  | 0x4d :: 0x89 :: 0xc1 :: _ => some ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩
  | 0x49 :: 0x39 :: 0xc9 :: _ => some ⟨.bin .cmp .q (.reg .r9) (.reg .rcx), 3⟩
  | 0x74 :: 0x79 :: _ => some ⟨.jcc .e 121, 2⟩
  | 0x4d :: 0x8b :: 0x51 :: 0xf0 :: _ => some ⟨.mov .q (.reg .r10) (.mem { base := some .r9, disp := -16 }), 4⟩
  | 0x4d :: 0x8b :: 0x59 :: 0xf8 :: _ => some ⟨.mov .q (.reg .r11) (.mem { base := some .r9, disp := -8 }), 4⟩
  | 0x4d :: 0x89 :: 0x11 :: _ => some ⟨.mov .q (.mem { base := some .r9 }) (.reg .r10), 3⟩
  | 0x4d :: 0x89 :: 0x59 :: 0x08 :: _ => some ⟨.mov .q (.mem { base := some .r9, disp := 8 }) (.reg .r11), 4⟩
  | 0x49 :: 0x83 :: 0xe9 :: 0x10 :: _ => some ⟨.bin .sub .q (.reg .r9) (.imm 0x10), 4⟩
  | 0xeb :: 0xe6 :: _ => some ⟨.jmp (.rel (-26)), 2⟩
  | 0x75 :: 0x70 :: _ => some ⟨.jcc .ne 112, 2⟩
  | 0x75 :: 0x04 :: _ => some ⟨.jcc .ne 4, 2⟩
  | 0x48 :: 0x83 :: 0xe9 :: 0x10 :: _ => some ⟨.bin .sub .q (.reg .rcx) (.imm 0x10), 4⟩
  | 0x4d :: 0x8b :: 0x50 :: 0xf0 :: _ => some ⟨.mov .q (.reg .r10) (.mem { base := some .r8, disp := -16 }), 4⟩
  | 0x4d :: 0x8b :: 0x58 :: 0xf8 :: _ => some ⟨.mov .q (.reg .r11) (.mem { base := some .r8, disp := -8 }), 4⟩
  | 0x48 :: 0x8d :: 0x41 :: 0xf8 :: _ => some ⟨.lea .q .rax { base := some .rcx, disp := -8 }, 4⟩
  | 0x48 :: 0x29 :: 0xf8 :: _ => some ⟨.bin .sub .q (.reg .rax) (.reg .rdi), 3⟩
  | 0x48 :: 0xc1 :: 0xe8 :: 0x04 :: _ => some ⟨.shift .shr .q (.reg .rax) (.imm8 0x4), 4⟩
  | 0x4c :: 0x8d :: 0x51 :: 0x10 :: _ => some ⟨.lea .q .r10 { base := some .rcx, disp := 16 }, 4⟩
  | 0x4d :: 0x39 :: 0xca :: _ => some ⟨.bin .cmp .q (.reg .r10) (.reg .r9), 3⟩
  | 0x74 :: 0x26 :: _ => some ⟨.jcc .e 38, 2⟩
  | 0x4d :: 0x39 :: 0xc2 :: _ => some ⟨.bin .cmp .q (.reg .r10) (.reg .r8), 3⟩
  | 0x74 :: 0x21 :: _ => some ⟨.jcc .e 33, 2⟩
  | 0x4d :: 0x8b :: 0x19 :: _ => some ⟨.mov .q (.reg .r11) (.mem { base := some .r9 }), 3⟩
  | 0x4d :: 0x89 :: 0x1a :: _ => some ⟨.mov .q (.mem { base := some .r10 }) (.reg .r11), 3⟩
  | 0x4d :: 0x89 :: 0x5a :: 0x08 :: _ => some ⟨.mov .q (.mem { base := some .r10, disp := 8 }) (.reg .r11), 4⟩
  | 0x49 :: 0x83 :: 0xc2 :: 0x10 :: _ => some ⟨.bin .add .q (.reg .r10) (.imm 0x10), 4⟩
  | 0xeb :: 0xda :: _ => some ⟨.jmp (.rel (-38)), 2⟩
  | 0x48 :: 0x89 :: 0x31 :: _ => some ⟨.mov .q (.mem { base := some .rcx }) (.reg .rsi), 3⟩
  | 0x48 :: 0x89 :: 0x51 :: 0x08 :: _ => some ⟨.mov .q (.mem { base := some .rcx, disp := 8 }) (.reg .rdx), 4⟩
  | 0x88 :: 0x07 :: _ => some ⟨.mov .b (.mem { base := some .rdi }) (.reg .rax), 2⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | 0xb8 :: 0x02 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 0x2), 5⟩
  | 0xb8 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 0x1), 5⟩
  | _ => none

def address (base : Val) (off : Nat) : Val := base + BitVec.ofNat 64 off

def HasImage (base : Val) (mem : Mem) : Prop :=
  ∀ i (bound : i < image.length), mem.read (address base i) = image[i].toBitVec

def fetch (base : Val) (s : Cpu) : Option Instr :=
  decode ((List.range image.length).map (fun i => UInt8.ofBitVec (s.mem.read (address base i)))
    |>.drop ((s.rip - base).toNat))

def operandAddress (kind : Access) (width : Nat) (s : Cpu) (next : Val) : Operand → List Event
  | .mem operand => [⟨kind, operand.addr s next, width⟩]
  | _ => []

def observe (ins : Instr) (s : Cpu) : Obs :=
  let next := s.rip + BitVec.ofNat 64 ins.len
  ⟨⟨.fetch, s.rip, ins.len⟩, (match ins.op with
    | .mov sz dst src => operandAddress .read sz.bytes s next src ++ operandAddress .write sz.bytes s next dst
    | .movx _ _ sz _ src => operandAddress .read sz.bytes s next src
    | .bin .cmp sz a b => operandAddress .read sz.bytes s next a ++ operandAddress .read sz.bytes s next b
    | .ret => [⟨.read, s.regs.rsp, 8⟩]
    | _ => []), []⟩

def transition (base continuation : Val) (s : Cpu) (trace : Obs) (t : Cpu) : Prop :=
  s.rip ≠ continuation ∧ s.ms = none ∧
  (s.rip - base).toNat ∈ offsets ∧
  ∃ ins, fetch base s = some ins ∧ trace = observe ins s ∧ t = step ins s

def memoryBytes (m : Mem) : ByteMemory := fun a =>
  if a < 2^64 then UInt8.ofBitVec (m.read (BitVec.ofNat 64 a)) else 0

def layout {p : Profile} (load : Load p) (s : Cpu) : Layout :=
  ⟨s.regs.rdi, s.regs.rsi, s.regs.rsp, load.actualEntry, load.actualCall + 5⟩

structure Admitted (p : Profile) (load : Load p) (s : Cpu) : Prop where
  linked : Linked p load (memoryBytes s.mem) (layout load s)
  pc : s.rip = load.actualEntry
  live : s.ms = none
  image : HasImage load.actualEntry s.mem
  codeCanonical : ∀ off ∈ offsets, canonical (address load.actualEntry off) = true
  continuation : s.mem.readSize .q s.regs.rsp = (layout load s).continuation
  continuationCanonical : canonical (layout load s).continuation = true

def preserved (r : GPR) : Prop :=
  r = .rbx ∨ r = .rbp ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

def registered (os : OS) : Model os.profile where
  Entry := Cpu
  State := Cpu
  image := image
  layout := layout
  initial := id
  admitted := Admitted os.profile
  step := fun load s => transition load.actualEntry (layout load s).continuation
  before := fun s => memoryBytes s.mem
  after := fun _ s => memoryBytes s.mem
  complete := fun load s t => t.rip = (layout load s).continuation
  abi := fun load s t => t.rip = (layout load s).continuation ∧ t.regs.rsp = s.regs.rsp + 8 ∧
    t.ms = none ∧ ∀ r, preserved r → t.regs.get r = s.regs.get r
  status := fun s => s.regs.rax
  bound := 256

end Quic.RangesAdd.X86_64
