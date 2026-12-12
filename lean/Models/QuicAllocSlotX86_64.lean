import X86.Semantics

namespace Quic.AllocSlot.X86_64

open X86

/-- Decoder restricted to the instruction encodings in the linked leaf. -/
def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x36 :: _ => some ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩
  | 0x48 :: 0x8b :: 0x12 :: _ => some ⟨.mov .q (.reg .rdx) (.mem { base := some .rdx }), 3⟩
  | 0x49 :: 0x89 :: 0xf8 :: _ => some ⟨.mov .q (.reg .r8) (.reg .rdi), 3⟩
  | 0x48 :: 0x85 :: 0xf6 :: _ => some ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩
  | 0x74 :: 0x3a :: _ => some ⟨.jcc .e 58, 2⟩
  | 0x41 :: 0x83 :: 0x78 :: 0x04 :: 0x00 :: _ => some ⟨.bin .cmp .d (.mem { base := some .r8, disp := 4 }) (.imm 0), 5⟩
  | 0x74 :: 0x08 :: _ => some ⟨.jcc .e 8, 2⟩
  | 0x49 :: 0x01 :: 0xd0 :: _ => some ⟨.bin .add .q (.reg .r8) (.reg .rdx), 3⟩
  | 0x48 :: 0xff :: 0xce :: _ => some ⟨.un .dec .q (.reg .rsi), 3⟩
  | 0xeb :: 0xec :: _ => some ⟨.jmp (.rel (-20)), 2⟩
  | 0x41 :: 0x8b :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.mem { base := some .r8 }), 3⟩
  | 0xff :: 0xc0 :: _ => some ⟨.un .inc .d (.reg .rax), 2⟩
  | 0x41 :: 0x89 :: 0x00 :: _ => some ⟨.mov .d (.mem { base := some .r8 }) (.reg .rax), 3⟩
  | 0x41 :: 0xc7 :: 0x40 :: 0x04 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.mem { base := some .r8, disp := 4 }) (.imm 1), 8⟩
  | 0x48 :: 0x83 :: 0xea :: 0x08 :: _ => some ⟨.bin .sub .q (.reg .rdx) (.imm 8), 4⟩
  | 0x49 :: 0xc7 :: 0x04 :: 0x10 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.mem { base := some .r8, index := some .rdx }) (.imm 0), 8⟩
  | 0x48 :: 0x83 :: 0xfa :: 0x08 :: _ => some ⟨.bin .cmp .q (.reg .rdx) (.imm 8), 4⟩
  | 0x75 :: 0xee :: _ => some ⟨.jcc .ne (-18), 2⟩
  | 0x49 :: 0x29 :: 0xf8 :: _ => some ⟨.bin .sub .q (.reg .r8) (.reg .rdi), 3⟩
  | 0x4c :: 0x89 :: 0x01 :: _ => some ⟨.mov .q (.mem { base := some .rcx }) (.reg .r8), 3⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | 0xb8 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
  | _ => none

def image : List UInt8 :=
  [0x48, 0x8b, 0x36,
   0x48, 0x8b, 0x12,
   0x49, 0x89, 0xf8,
   0x48, 0x85, 0xf6,
   0x74, 0x3a,
   0x41, 0x83, 0x78, 0x04, 0x00,
   0x74, 0x08,
   0x49, 0x01, 0xd0,
   0x48, 0xff, 0xce,
   0xeb, 0xec,
   0x41, 0x8b, 0x00,
   0xff, 0xc0,
   0x41, 0x89, 0x00,
   0x41, 0xc7, 0x40, 0x04, 0x01, 0x00, 0x00, 0x00,
   0x48, 0x83, 0xea, 0x08,
   0x49, 0xc7, 0x04, 0x10, 0x00, 0x00, 0x00, 0x00,
   0x48, 0x83, 0xfa, 0x08,
   0x75, 0xee,
   0x49, 0x29, 0xf8,
   0x4c, 0x89, 0x01,
   0x31, 0xc0,
   0xc3,
   0xb8, 0x01, 0x00, 0x00, 0x00,
   0xc3]

def sites : List Nat := [0, 3, 6, 9, 12, 14, 19, 21, 24, 27, 29, 32, 34, 37, 45, 49, 57, 61, 63, 66, 69, 71, 72, 77]

def addr (base : Val) (off : Nat) : Val := base + BitVec.ofNat 64 off

def HasImage (base : Val) (mem : Mem) : Prop :=
  ∀ i, i < image.length → mem.read (addr base i) = image[i]!.toBitVec

def fetch (base : Val) (s : Cpu) : Option Instr :=
  decode ((List.range image.length).map (fun i => UInt8.ofBitVec (s.mem.read (addr base i)))
    |>.drop ((s.rip - base).toNat))

end Quic.AllocSlot.X86_64
