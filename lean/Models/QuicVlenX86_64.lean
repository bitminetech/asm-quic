import X86.Program

namespace Quic.Vlen.X86_64
open X86

/-- Exact x86-64 function image, excluding alignment padding. -/
def bytes : List UInt8 :=
  [0x48,0x8b,0x17,0xb8,0x01,0x00,0x00,0x00,0x48,0x83,0xfa,0x40,0x72,0x21,
   0xb8,0x02,0x00,0x00,0x00,0x48,0x81,0xfa,0x00,0x40,0x00,0x00,0x72,0x13,
   0xb8,0x04,0x00,0x00,0x00,0x48,0x81,0xfa,0x00,0x00,0x00,0x40,0x72,0x05,
   0xb8,0x08,0x00,0x00,0x00,0x48,0x89,0x06,0x31,0xc0,0xc3]

def instructions : List Instr :=
  [⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩,
   ⟨.mov .d (.reg .rax) (.imm 1), 5⟩,
   ⟨.bin .cmp .q (.reg .rdx) (.imm 64), 4⟩,
   ⟨.jcc .b 33, 2⟩,
   ⟨.mov .d (.reg .rax) (.imm 2), 5⟩,
   ⟨.bin .cmp .q (.reg .rdx) (.imm 16384), 7⟩,
   ⟨.jcc .b 19, 2⟩,
   ⟨.mov .d (.reg .rax) (.imm 4), 5⟩,
   ⟨.bin .cmp .q (.reg .rdx) (.imm 1073741824), 7⟩,
   ⟨.jcc .b 5, 2⟩,
   ⟨.mov .d (.reg .rax) (.imm 8), 5⟩,
   ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat := [0,3,8,12,14,19,26,28,33,40,42,47,50,52]

/-- Byte-to-instruction table is a scoped decoder for this fixed image. -/
def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x17 :: _ => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩
  | 0xb8 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
  | 0x48 :: 0x83 :: 0xfa :: 0x40 :: _ => some ⟨.bin .cmp .q (.reg .rdx) (.imm 64), 4⟩
  | 0x72 :: 0x21 :: _ => some ⟨.jcc .b 33, 2⟩
  | 0xb8 :: 0x02 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 2), 5⟩
  | 0x48 :: 0x81 :: 0xfa :: 0x00 :: 0x40 :: 0x00 :: 0x00 :: _ => some ⟨.bin .cmp .q (.reg .rdx) (.imm 16384), 7⟩
  | 0x72 :: 0x13 :: _ => some ⟨.jcc .b 19, 2⟩
  | 0xb8 :: 0x04 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 4), 5⟩
  | 0x48 :: 0x81 :: 0xfa :: 0x00 :: 0x00 :: 0x00 :: 0x40 :: _ => some ⟨.bin .cmp .q (.reg .rdx) (.imm 1073741824), 7⟩
  | 0x72 :: 0x05 :: _ => some ⟨.jcc .b 5, 2⟩
  | 0xb8 :: 0x08 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 8), 5⟩
  | 0x48 :: 0x89 :: 0x06 :: _ => some ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def program (base : Val) : Program :=
  ⟨(offsets.zip instructions).map fun (offset, instr) => (base + BitVec.ofNat 64 offset, instr)⟩

end Quic.Vlen.X86_64
