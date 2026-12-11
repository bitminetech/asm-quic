import X86.Semantics

namespace Quic.RangesRemove.X86_64
open X86

/-- This decoder covers the instructions in the independently pinned leaf. -/
def decode : List UInt8 → Option Instr
  | 0x0f :: 0xb6 :: 0x0f :: _ => some ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi }), 3⟩
  | 0x48 :: 0x8b :: 0x16 :: _ => some ⟨.mov .q (.reg .rdx) (.mem { base := some .rsi }), 3⟩
  | 0x48 :: 0x3b :: 0x4e :: 0x08 :: _ => some ⟨.bin .cmp .q (.reg .rcx) (.mem { base := some .rsi, disp := 8 }), 4⟩
  | 0x77 :: 0x37 :: _ => some ⟨.jcc .a 55, 2⟩
  | 0x48 :: 0x39 :: 0xca :: _ => some ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩
  | 0x73 :: 0x32 :: _ => some ⟨.jcc .ae 50, 2⟩
  | 0x4c :: 0x8d :: 0x4f :: 0x08 :: _ => some ⟨.lea .q .r9 { base := some .rdi, disp := 8 }, 4⟩
  | 0x4c :: 0x8d :: 0x52 :: 0x01 :: _ => some ⟨.lea .q .r10 { base := some .rdx, disp := 1 }, 4⟩
  | 0x49 :: 0x39 :: 0xca :: _ => some ⟨.bin .cmp .q (.reg .r10) (.reg .rcx), 3⟩
  | 0x73 :: 0x1e :: _ => some ⟨.jcc .ae 30, 2⟩
  | 0x4d :: 0x89 :: 0xd3 :: _ => some ⟨.mov .q (.reg .r11) (.reg .r10), 3⟩
  | 0x49 :: 0xc1 :: 0xe3 :: 0x04 :: _ => some ⟨.shift .shl .q (.reg .r11) (.imm8 4), 4⟩
  | 0x4d :: 0x01 :: 0xcb :: _ => some ⟨.bin .add .q (.reg .r11) (.reg .r9), 3⟩
  | 0x49 :: 0x8b :: 0x03 :: _ => some ⟨.mov .q (.reg .rax) (.mem { base := some .r11 }), 3⟩
  | 0x49 :: 0x89 :: 0x43 :: 0xf0 :: _ => some ⟨.mov .q (.mem { base := some .r11, disp := -16 }) (.reg .rax), 4⟩
  | 0x49 :: 0x8b :: 0x43 :: 0x08 :: _ => some ⟨.mov .q (.reg .rax) (.mem { base := some .r11, disp := 8 }), 4⟩
  | 0x49 :: 0x89 :: 0x43 :: 0xf8 :: _ => some ⟨.mov .q (.mem { base := some .r11, disp := -8 }) (.reg .rax), 4⟩
  | 0x4c :: 0x89 :: 0xd2 :: _ => some ⟨.mov .q (.reg .rdx) (.reg .r10), 3⟩
  | 0xeb :: 0xd9 :: _ => some ⟨.jmp (.rel (-39)), 2⟩
  | 0xff :: 0xc9 :: _ => some ⟨.un .dec .d (.reg .rcx), 2⟩
  | 0x88 :: 0x0f :: _ => some ⟨.mov .b (.mem { base := some .rdi }) (.reg .rcx), 2⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | 0xb8 :: 0x02 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 2), 5⟩
  | _ => none

def image : List UInt8 :=
  [0x0f, 0xb6, 0x0f,
   0x48, 0x8b, 0x16,
   0x48, 0x3b, 0x4e, 0x08,
   0x77, 0x37,
   0x48, 0x39, 0xca,
   0x73, 0x32,
   0x4c, 0x8d, 0x4f, 0x08,
   0x4c, 0x8d, 0x52, 0x01,
   0x49, 0x39, 0xca,
   0x73, 0x1e,
   0x4d, 0x89, 0xd3,
   0x49, 0xc1, 0xe3, 0x04,
   0x4d, 0x01, 0xcb,
   0x49, 0x8b, 0x03,
   0x49, 0x89, 0x43, 0xf0,
   0x49, 0x8b, 0x43, 0x08,
   0x49, 0x89, 0x43, 0xf8,
   0x4c, 0x89, 0xd2,
   0xeb, 0xd9,
   0xff, 0xc9,
   0x88, 0x0f,
   0x31, 0xc0,
   0xc3,
   0xb8, 0x02, 0x00, 0x00, 0x00,
   0xc3]

def offsets : List Nat := [0, 3, 6, 10, 12, 15, 17, 21, 25, 28, 30, 33, 37, 40, 43, 47, 51, 55, 58, 60, 62, 64, 66, 67, 72]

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

def rangeSource (s : Cpu) : Val :=
  s.regs.r9 + ((s.regs.rdx + 1) <<< (4 : Nat))

def shiftRAM (s : Cpu) : Mem :=
  let a := rangeSource s
  let m1 := s.mem.writeSize .q (a - 16) (s.mem.readSize .q a)
  m1.writeSize .q (a - 8) (m1.readSize .q (a + 8))

end Quic.RangesRemove.X86_64
