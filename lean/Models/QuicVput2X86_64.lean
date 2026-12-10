import X86.Program

namespace Quic.Vput2.X86_64
open X86

/-- Candidate image; target artifacts and the decoder are checked separately. -/
def bytes : List UInt8 :=
  [0x48, 0x8b, 0x0f, 0x89, 0xc8, 0xc1, 0xe8, 0x08, 0x83, 0xc8,
   0x40, 0x88, 0x06, 0x88, 0x4e, 0x01, 0x31, 0xc0, 0xc3]

def output (offset : Val) : Ea := { base := some .rsi, disp := offset }

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x0f :: _ => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi}), 3⟩
  | 0x89 :: 0xc8 :: _ => some ⟨.mov .d (.reg .rax) (.reg .rcx), 2⟩
  | 0xc1 :: 0xe8 :: 0x08 :: _ => some ⟨.shift .shr .d (.reg .rax) (.imm8 8), 3⟩
  | 0x83 :: 0xc8 :: 0x40 :: _ => some ⟨.bin .or .d (.reg .rax) (.imm 64), 3⟩
  | 0x88 :: 0x06 :: _ => some ⟨.mov .b (.mem (output 0)) (.reg .rax), 2⟩
  | 0x88 :: 0x4e :: 0x01 :: _ => some ⟨.mov .b (.mem (output 1)) (.reg .rcx), 3⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def instructions : List Instr :=
  [⟨.mov .q (.reg .rcx) (.mem {base := some .rdi}), 3⟩,
   ⟨.mov .d (.reg .rax) (.reg .rcx), 2⟩,
   ⟨.shift .shr .d (.reg .rax) (.imm8 8), 3⟩,
   ⟨.bin .or .d (.reg .rax) (.imm 64), 3⟩,
   ⟨.mov .b (.mem (output 0)) (.reg .rax), 2⟩,
   ⟨.mov .b (.mem (output 1)) (.reg .rcx), 3⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat := [0, 3, 5, 8, 11, 13, 16, 18]

theorem decode_bytes : offsets.map (fun off => decode (bytes.drop off)) = instructions.map some := by
  decide +kernel

def program (base : Val) : Program :=
  ⟨(offsets.zip instructions).map fun (offset, instr) => (base + BitVec.ofNat 64 offset, instr)⟩

def prefixState (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => step instructions[n]! (prefixState s n)

def executeBody (s : Cpu) : Cpu :=
  (instructions.take 7).foldl (fun st instr => step instr st) s

def execute (s : Cpu) : Cpu := step ⟨.ret, 1⟩ (executeBody s)

def writeBytes (memory : Mem) (address : Val) : List (BitVec 8) → Mem
  | [] => memory
  | byte :: rest => writeBytes (memory.write address byte) (address + 1) rest

end Quic.Vput2.X86_64
