import X86.Semantics

namespace Quic.RangeRemove.X86_64
open X86

/-- This decoder covers the instructions in the independently pinned leaf. -/
def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x57 :: 0x48 :: _ => some ⟨.mov .q (.reg .rdx) (.mem { base := some .rdi, disp := 72 }), 4⟩
  | 0x48 :: 0x8b :: 0x36 :: _ => some ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩
  | 0x48 :: 0x83 :: 0xfa :: 0x0c :: _ => some ⟨.bin .cmp .q (.reg .rdx) (.imm 12), 4⟩
  | 0x77 :: 0x3a :: _ => some ⟨.jcc .a 58, 2⟩
  | 0x48 :: 0x39 :: 0xd6 :: _ => some ⟨.bin .cmp .q (.reg .rsi) (.reg .rdx), 3⟩
  | 0x73 :: 0x35 :: _ => some ⟨.jcc .ae 53, 2⟩
  | 0x48 :: 0x8d :: 0x4f :: 0x50 :: _ => some ⟨.lea .q .rcx { base := some .rdi, disp := 80 }, 4⟩
  | 0x4c :: 0x8d :: 0x46 :: 0x01 :: _ => some ⟨.lea .q .r8 { base := some .rsi, disp := 1 }, 4⟩
  | 0x49 :: 0x39 :: 0xd0 :: _ => some ⟨.bin .cmp .q (.reg .r8) (.reg .rdx), 3⟩
  | 0x73 :: 0x1e :: _ => some ⟨.jcc .ae 30, 2⟩
  | 0x4d :: 0x89 :: 0xc1 :: _ => some ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩
  | 0x49 :: 0xc1 :: 0xe1 :: 0x04 :: _ => some ⟨.shift .shl .q (.reg .r9) (.imm8 4), 4⟩
  | 0x49 :: 0x01 :: 0xc9 :: _ => some ⟨.bin .add .q (.reg .r9) (.reg .rcx), 3⟩
  | 0x49 :: 0x8b :: 0x01 :: _ => some ⟨.mov .q (.reg .rax) (.mem { base := some .r9 }), 3⟩
  | 0x49 :: 0x89 :: 0x41 :: 0xf0 :: _ => some ⟨.mov .q (.mem { base := some .r9, disp := -16 }) (.reg .rax), 4⟩
  | 0x49 :: 0x8b :: 0x41 :: 0x08 :: _ => some ⟨.mov .q (.reg .rax) (.mem { base := some .r9, disp := 8 }), 4⟩
  | 0x49 :: 0x89 :: 0x41 :: 0xf8 :: _ => some ⟨.mov .q (.mem { base := some .r9, disp := -8 }) (.reg .rax), 4⟩
  | 0x4c :: 0x89 :: 0xc6 :: _ => some ⟨.mov .q (.reg .rsi) (.reg .r8), 3⟩
  | 0xeb :: 0xd9 :: _ => some ⟨.jmp (.rel (-39)), 2⟩
  | 0x48 :: 0xff :: 0xca :: _ => some ⟨.un .dec .q (.reg .rdx), 3⟩
  | 0x48 :: 0x89 :: 0x57 :: 0x48 :: _ => some ⟨.mov .q (.mem { base := some .rdi, disp := 72 }) (.reg .rdx), 4⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | 0xb8 :: 0x02 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 2), 5⟩
  | _ => none

def image : List UInt8 :=
  [0x48, 0x8b, 0x57, 0x48,
   0x48, 0x8b, 0x36,
   0x48, 0x83, 0xfa, 0x0c,
   0x77, 0x3a,
   0x48, 0x39, 0xd6,
   0x73, 0x35,
   0x48, 0x8d, 0x4f, 0x50,
   0x4c, 0x8d, 0x46, 0x01,
   0x49, 0x39, 0xd0,
   0x73, 0x1e,
   0x4d, 0x89, 0xc1,
   0x49, 0xc1, 0xe1, 0x04,
   0x49, 0x01, 0xc9,
   0x49, 0x8b, 0x01,
   0x49, 0x89, 0x41, 0xf0,
   0x49, 0x8b, 0x41, 0x08,
   0x49, 0x89, 0x41, 0xf8,
   0x4c, 0x89, 0xc6,
   0xeb, 0xd9,
   0x48, 0xff, 0xca,
   0x48, 0x89, 0x57, 0x48,
   0x31, 0xc0,
   0xc3,
   0xb8, 0x02, 0x00, 0x00, 0x00,
   0xc3]

def offsets : List Nat := [0, 4, 7, 11, 13, 16, 18, 22, 26, 29, 31, 34, 38, 41, 44, 48, 52, 56, 59, 61, 64, 68, 70, 71, 76]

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
  s.regs.rcx + ((s.regs.rsi + 1) <<< (4 : Nat))

def shiftRAM (s : Cpu) : Mem :=
  let a := rangeSource s
  let m1 := s.mem.writeSize .q (a - 16) (s.mem.readSize .q a)
  m1.writeSize .q (a - 8) (m1.readSize .q (a + 8))

end Quic.RangeRemove.X86_64
