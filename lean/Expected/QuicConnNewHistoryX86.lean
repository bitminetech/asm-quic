import X86.Semantics

namespace Quic.ConnNew.X86_64

open X86

def descriptorImage : List UInt8 :=
  [0x48, 0xc1, 0xe0, 0x07,
   0x48, 0x03, 0x83, 0x90, 0x08, 0, 0, 0x4c, 0x01, 0xf8,
   0x48, 0xc7, 0x00, 0, 0, 0, 0,
   0x48, 0xc7, 0x40, 8, 0, 0, 0, 0,
   0x48, 0xc7, 0x40, 16, 0, 0, 0, 0]

def descriptorInstructions : List Instr :=
  [⟨.shift .shl .q (.reg .rax) (.imm8 7), 4⟩,
   ⟨.bin .add .q (.reg .rax) (.mem {base := some .rbx, disp := 0x890}), 7⟩,
   ⟨.bin .add .q (.reg .rax) (.reg .r15), 3⟩,
   ⟨.mov .q (.mem {base := some .rax}) (.imm 0), 7⟩,
   ⟨.mov .q (.mem {base := some .rax, disp := 8}) (.imm 0), 8⟩,
   ⟨.mov .q (.mem {base := some .rax, disp := 16}) (.imm 0), 8⟩]

/-- Decoder for the exact opcode and operand encodings in this segment. -/
def decodeDescriptor : List UInt8 → Option Instr
  | 0x48 :: 0xc1 :: 0xe0 :: 7 :: _ => some ⟨.shift .shl .q (.reg .rax) (.imm8 7), 4⟩
  | 0x48 :: 0x03 :: 0x83 :: 0x90 :: 8 :: 0 :: 0 :: _ =>
    some ⟨.bin .add .q (.reg .rax) (.mem {base := some .rbx, disp := 0x890}), 7⟩
  | 0x4c :: 0x01 :: 0xf8 :: _ => some ⟨.bin .add .q (.reg .rax) (.reg .r15), 3⟩
  | 0x48 :: 0xc7 :: 0x00 :: 0 :: 0 :: 0 :: 0 :: _ =>
    some ⟨.mov .q (.mem {base := some .rax}) (.imm 0), 7⟩
  | 0x48 :: 0xc7 :: 0x40 :: 8 :: 0 :: 0 :: 0 :: 0 :: _ =>
    some ⟨.mov .q (.mem {base := some .rax, disp := 8}) (.imm 0), 8⟩
  | 0x48 :: 0xc7 :: 0x40 :: 16 :: 0 :: 0 :: 0 :: 0 :: _ =>
    some ⟨.mov .q (.mem {base := some .rax, disp := 16}) (.imm 0), 8⟩
  | _ => none

def DecodeExpected : Prop :=
  ([0, 4, 11, 14, 21, 29] : List Nat).map (fun n => decodeDescriptor (descriptorImage.drop n)) =
    descriptorInstructions.map some

def descriptorAddress (s : Cpu) : Val :=
  s.regs.r15 + s.mem.readSize .q (s.regs.rbx + 0x890) + (s.regs.rax <<< (7 : Nat))

def MemoryExpected : Prop :=
  ∀ s : Cpu, s.ms = none →
    let address := descriptorAddress s
    let result := descriptorInstructions.foldl (fun state instruction => step instruction state) s
    result.mem = ((s.mem.writeSize .q address 0).writeSize .q (address + 8) 0).writeSize .q (address + 16) 0 ∧
    result.regs = {s.regs with rax := address} ∧ result.rip = s.rip + 37 ∧ result.ms = none

end Quic.ConnNew.X86_64
