import X86.Semantics

namespace Quic.Vput.X86_64
open X86

/-- Exact linked leaf bytes, excluding the alignment pad after the final return. -/
def bytes : List UInt8 :=
  [0x48, 0x8b, 0x07, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x83, 0xf8, 0x40,
   0x72, 0x3a, 0xb9, 0x02, 0x00, 0x00, 0x00, 0x48, 0x3d, 0x00, 0x40, 0x00,
   0x00, 0x72, 0x28, 0xb9, 0x04, 0x00, 0x00, 0x00, 0x48, 0x3d, 0x00, 0x00,
   0x00, 0x40, 0x72, 0x14, 0xb9, 0x08, 0x00, 0x00, 0x00, 0x49, 0xb8, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xc0, 0x4c, 0x09, 0xc0, 0xeb, 0x0c,
   0x0d, 0x00, 0x00, 0x00, 0x80, 0xeb, 0x05, 0x0d, 0x00, 0x40, 0x00, 0x00,
   0x48, 0x3b, 0x0e, 0x77, 0x17, 0x48, 0x89, 0x0a, 0x48, 0x83, 0xe9, 0x01,
   0x88, 0x44, 0x0a, 0x08, 0x48, 0xc1, 0xe8, 0x08, 0x48, 0x85, 0xc9, 0x75,
   0xef, 0x31, 0xc0, 0xc3, 0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]

def sites : List Nat := [0, 3, 8, 12, 14, 19, 25, 27, 32, 38, 40, 45, 55, 58, 60,
   65, 67, 72, 75, 77, 80, 84, 88, 92, 95, 97, 99, 100, 105]

/-- Scoped decoder for the instruction encodings in the frozen leaf. -/
def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x07 :: _ =>
      some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi}), 3⟩
  | 0xb9 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ =>
      some ⟨.mov .d (.reg .rcx) (.imm 1), 5⟩
  | 0x48 :: 0x83 :: 0xf8 :: 0x40 :: _ =>
      some ⟨.bin .cmp .q (.reg .rax) (.imm 64), 4⟩
  | 0x72 :: 0x3a :: _ =>
      some ⟨.jcc .b 58, 2⟩
  | 0xb9 :: 0x02 :: 0x00 :: 0x00 :: 0x00 :: _ =>
      some ⟨.mov .d (.reg .rcx) (.imm 2), 5⟩
  | 0x48 :: 0x3d :: 0x00 :: 0x40 :: 0x00 :: 0x00 :: _ =>
      some ⟨.bin .cmp .q (.reg .rax) (.imm 16384), 6⟩
  | 0x72 :: 0x28 :: _ =>
      some ⟨.jcc .b 40, 2⟩
  | 0xb9 :: 0x04 :: 0x00 :: 0x00 :: 0x00 :: _ =>
      some ⟨.mov .d (.reg .rcx) (.imm 4), 5⟩
  | 0x48 :: 0x3d :: 0x00 :: 0x00 :: 0x00 :: 0x40 :: _ =>
      some ⟨.bin .cmp .q (.reg .rax) (.imm 1073741824), 6⟩
  | 0x72 :: 0x14 :: _ =>
      some ⟨.jcc .b 20, 2⟩
  | 0xb9 :: 0x08 :: 0x00 :: 0x00 :: 0x00 :: _ =>
      some ⟨.mov .d (.reg .rcx) (.imm 8), 5⟩
  | 0x49 :: 0xb8 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0xc0 :: _ =>
      some ⟨.mov .q (.reg .r8) (.imm (-4611686018427387904)), 10⟩
  | 0x4c :: 0x09 :: 0xc0 :: _ =>
      some ⟨.bin .or .q (.reg .rax) (.reg .r8), 3⟩
  | 0xeb :: 0x0c :: _ =>
      some ⟨.jmp (.rel 12), 2⟩
  | 0x0d :: 0x00 :: 0x00 :: 0x00 :: 0x80 :: _ =>
      some ⟨.bin .or .d (.reg .rax) (.imm 2147483648), 5⟩
  | 0xeb :: 0x05 :: _ =>
      some ⟨.jmp (.rel 5), 2⟩
  | 0x0d :: 0x00 :: 0x40 :: 0x00 :: 0x00 :: _ =>
      some ⟨.bin .or .d (.reg .rax) (.imm 16384), 5⟩
  | 0x48 :: 0x3b :: 0x0e :: _ =>
      some ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩
  | 0x77 :: 0x17 :: _ =>
      some ⟨.jcc .a 23, 2⟩
  | 0x48 :: 0x89 :: 0x0a :: _ =>
      some ⟨.mov .q (.mem {base := some .rdx}) (.reg .rcx), 3⟩
  | 0x48 :: 0x83 :: 0xe9 :: 0x01 :: _ =>
      some ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩
  | 0x88 :: 0x44 :: 0x0a :: 0x08 :: _ =>
      some ⟨.mov .b (.mem {base := some .rdx, index := some .rcx, disp := 8}) (.reg .rax), 4⟩
  | 0x48 :: 0xc1 :: 0xe8 :: 0x08 :: _ =>
      some ⟨.shift .shr .q (.reg .rax) (.imm8 8), 4⟩
  | 0x48 :: 0x85 :: 0xc9 :: _ =>
      some ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
  | 0x75 :: 0xef :: _ =>
      some ⟨.jcc .ne (-17), 2⟩
  | 0x31 :: 0xc0 :: _ =>
      some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ =>
      some ⟨.ret, 1⟩
  | 0xb8 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ =>
      some ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
  | _ => none

def memoryImage (base : Val) (memory : Mem) : List UInt8 :=
  (List.range bytes.length).map fun i => UInt8.ofBitVec (memory.read (base + BitVec.ofNat 64 i))

def fetch (base : Val) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop (s.rip - base).toNat)

inductive Observation where
  | fetch (address : Val)
  | read (address : Val) (size : Nat)
  | write (address : Val) (size : Nat)
  | returnTo (address : Val)
  deriving DecidableEq

def observe (s : Cpu) (i : Instr) : List Observation :=
  let next := s.rip + BitVec.ofNat 64 i.len
  .fetch s.rip ::
    match i.op with
    | .mov .q _ (.mem a) | .bin .cmp .q _ (.mem a) => [.read (a.addr s next) 8]
    | .mov .q (.mem a) _ => [.write (a.addr s next) 8]
    | .mov .b (.mem a) _ => [.write (a.addr s next) 1]
    | .ret => [.read s.regs.rsp 8, .returnTo (s.mem.readSize .q s.regs.rsp)]
    | _ => []

def run (base : Val) : Nat → Cpu → Option (Cpu × List Observation)
  | 0, s => some (s, [])
  | n + 1, s => do
      if s.ms.isSome then none else
        let instr ← fetch base s
        let (final, trace) ← run base n (step instr s)
        return (final, observe s instr ++ trace)

end Quic.Vput.X86_64
