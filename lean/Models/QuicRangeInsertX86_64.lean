import X86.Semantics

namespace Quic.RangeInsert.X86_64
open X86

/-- Decode the exact instruction forms used by the independently pinned leaf. -/
def decode : List UInt8 → Option Instr
  | 0x4c :: 0x8b :: 0x47 :: 0x48 :: _ => some ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 72 }), 4⟩
  | 0x48 :: 0x8b :: 0x36 :: _ => some ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩
  | 0x49 :: 0x83 :: 0xf8 :: 0x0c :: _ => some ⟨.bin .cmp .q (.reg .r8) (.imm 12), 4⟩
  | 0x77 :: 0x57 :: _ => some ⟨.jcc .a 87, 2⟩
  | 0x4c :: 0x39 :: 0xc6 :: _ => some ⟨.bin .cmp .q (.reg .rsi) (.reg .r8), 3⟩
  | 0x77 :: 0x52 :: _ => some ⟨.jcc .a 82, 2⟩
  | 0x48 :: 0x83 :: 0xfe :: 0x0c :: _ => some ⟨.bin .cmp .q (.reg .rsi) (.imm 12), 4⟩
  | 0x74 :: 0x49 :: _ => some ⟨.jcc .e 73, 2⟩
  | 0x72 :: 0x03 :: _ => some ⟨.jcc .b 3, 2⟩
  | 0x49 :: 0xff :: 0xc8 :: _ => some ⟨.un .dec .q (.reg .r8), 3⟩
  | 0x48 :: 0x8b :: 0x12 :: _ => some ⟨.mov .q (.reg .rdx) (.mem { base := some .rdx }), 3⟩
  | 0x4d :: 0x89 :: 0xc1 :: _ => some ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩
  | 0x49 :: 0x39 :: 0xf1 :: _ => some ⟨.bin .cmp .q (.reg .r9) (.reg .rsi), 3⟩
  | 0x76 :: 0x1f :: _ => some ⟨.jcc .be 31, 2⟩
  | 0x4c :: 0x89 :: 0xc8 :: _ => some ⟨.mov .q (.reg .rax) (.reg .r9), 3⟩
  | 0x48 :: 0xc1 :: 0xe0 :: 0x04 :: _ => some ⟨.shift .shl .q (.reg .rax) (.imm8 4), 4⟩
  | 0x48 :: 0x01 :: 0xf8 :: _ => some ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩
  | 0x4c :: 0x8b :: 0x50 :: 0x40 :: _ => some ⟨.mov .q (.reg .r10) (.mem { base := some .rax, disp := 64 }), 4⟩
  | 0x4c :: 0x8b :: 0x58 :: 0x48 :: _ => some ⟨.mov .q (.reg .r11) (.mem { base := some .rax, disp := 72 }), 4⟩
  | 0x4c :: 0x89 :: 0x50 :: 0x50 :: _ => some ⟨.mov .q (.mem { base := some .rax, disp := 80 }) (.reg .r10), 4⟩
  | 0x4c :: 0x89 :: 0x58 :: 0x58 :: _ => some ⟨.mov .q (.mem { base := some .rax, disp := 88 }) (.reg .r11), 4⟩
  | 0x49 :: 0xff :: 0xc9 :: _ => some ⟨.un .dec .q (.reg .r9), 3⟩
  | 0xeb :: 0xdc :: _ => some ⟨.jmp (.rel (-36)), 2⟩
  | 0x48 :: 0xc1 :: 0xe6 :: 0x04 :: _ => some ⟨.shift .shl .q (.reg .rsi) (.imm8 4), 4⟩
  | 0x48 :: 0x01 :: 0xfe :: _ => some ⟨.bin .add .q (.reg .rsi) (.reg .rdi), 3⟩
  | 0x48 :: 0x89 :: 0x56 :: 0x50 :: _ => some ⟨.mov .q (.mem { base := some .rsi, disp := 80 }) (.reg .rdx), 4⟩
  | 0x48 :: 0x89 :: 0x56 :: 0x58 :: _ => some ⟨.mov .q (.mem { base := some .rsi, disp := 88 }) (.reg .rdx), 4⟩
  | 0x49 :: 0xff :: 0xc0 :: _ => some ⟨.un .inc .q (.reg .r8), 3⟩
  | 0x4c :: 0x89 :: 0x47 :: 0x48 :: _ => some ⟨.mov .q (.mem { base := some .rdi, disp := 72 }) (.reg .r8), 4⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | 0xb8 :: 0x02 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 2), 5⟩
  | _ => none

def image : List UInt8 :=
  [0x4c, 0x8b, 0x47, 0x48, 0x48, 0x8b, 0x36, 0x49,
   0x83, 0xf8, 0x0c, 0x77, 0x57, 0x4c, 0x39, 0xc6,
   0x77, 0x52, 0x48, 0x83, 0xfe, 0x0c, 0x74, 0x49,
   0x49, 0x83, 0xf8, 0x0c, 0x72, 0x03, 0x49, 0xff,
   0xc8, 0x48, 0x8b, 0x12, 0x4d, 0x89, 0xc1, 0x49,
   0x39, 0xf1, 0x76, 0x1f, 0x4c, 0x89, 0xc8, 0x48,
   0xc1, 0xe0, 0x04, 0x48, 0x01, 0xf8, 0x4c, 0x8b,
   0x50, 0x40, 0x4c, 0x8b, 0x58, 0x48, 0x4c, 0x89,
   0x50, 0x50, 0x4c, 0x89, 0x58, 0x58, 0x49, 0xff,
   0xc9, 0xeb, 0xdc, 0x48, 0xc1, 0xe6, 0x04, 0x48,
   0x01, 0xfe, 0x48, 0x89, 0x56, 0x50, 0x48, 0x89,
   0x56, 0x58, 0x49, 0xff, 0xc0, 0x4c, 0x89, 0x47,
   0x48, 0x31, 0xc0, 0xc3, 0xb8, 0x02, 0x00, 0x00,
   0x00, 0xc3]

def offsets : List Nat :=
  [0, 4, 7, 11, 13, 16, 18, 22, 24, 28, 30, 33, 36, 39, 42, 44, 47, 51, 54, 58, 62, 66, 70, 73, 75, 79, 82, 86, 90, 93, 97, 99, 100, 105]

def addr (base : Val) (off : Nat) : Val := base + BitVec.ofNat 64 off

def HasImage (base : Val) (mem : Mem) : Prop :=
  ∀ i, i < image.length →
    mem.read (addr base i) = UInt8.toBitVec image[i]!

def fetch (base : Val) (s : Cpu) : Option Instr :=
  decode ((List.range image.length).map (fun i => UInt8.ofBitVec (s.mem.read (addr base i)))
    |>.drop ((s.rip - base).toNat))

inductive CountedSteps (base : Val) : Nat → Cpu → Cpu → Prop where
  | zero (s : Cpu) : CountedSteps base 0 s s
  | next {n : Nat} {s t : Cpu} {i : Instr} (live : s.ms = none) (loaded : fetch base s = some i)
      (tail : CountedSteps base n (step i s) t) : CountedSteps base (n+1) s t

end Quic.RangeInsert.X86_64
