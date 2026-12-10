import X86.Program

namespace Quic.Put24.X86_64
open X86

/-- Instruction bytes observed in the Linux x86-64 relocatable object.
    Their equality to a final executable has not yet been checked. -/
def bytes : List UInt8 :=
  [0x48, 0x8b, 0x0f, 0x89, 0xc8, 0xc1, 0xe8, 0x10, 0x88, 0x06,
   0x89, 0xc8, 0xc1, 0xe8, 0x08, 0x88, 0x46, 0x01, 0x88, 0x4e, 0x02,
   0x31, 0xc0, 0xc3]

def output (offset : Val) : Ea := { base := some .rsi, disp := offset }

/-- Restricted decoder for this observed sequence; correspondence with a
    separately checked decoder remains a trust obligation. -/
def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x0f :: _ => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi}), 3⟩
  | 0x89 :: 0xc8 :: _ => some ⟨.mov .d (.reg .rax) (.reg .rcx), 2⟩
  | 0xc1 :: 0xe8 :: 0x10 :: _ => some ⟨.shift .shr .d (.reg .rax) (.imm8 16), 3⟩
  | 0x88 :: 0x06 :: _ => some ⟨.mov .b (.mem (output 0)) (.reg .rax), 2⟩
  | 0xc1 :: 0xe8 :: 0x08 :: _ => some ⟨.shift .shr .d (.reg .rax) (.imm8 8), 3⟩
  | 0x88 :: 0x46 :: 0x01 :: _ => some ⟨.mov .b (.mem (output 1)) (.reg .rax), 3⟩
  | 0x88 :: 0x4e :: 0x02 :: _ => some ⟨.mov .b (.mem (output 2)) (.reg .rcx), 3⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def instructions : List Instr :=
  [⟨.mov .q (.reg .rcx) (.mem {base := some .rdi}), 3⟩,
   ⟨.mov .d (.reg .rax) (.reg .rcx), 2⟩,
   ⟨.shift .shr .d (.reg .rax) (.imm8 16), 3⟩,
   ⟨.mov .b (.mem (output 0)) (.reg .rax), 2⟩,
   ⟨.mov .d (.reg .rax) (.reg .rcx), 2⟩,
   ⟨.shift .shr .d (.reg .rax) (.imm8 8), 3⟩,
   ⟨.mov .b (.mem (output 1)) (.reg .rax), 3⟩,
   ⟨.mov .b (.mem (output 2)) (.reg .rcx), 3⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat := [0, 3, 5, 8, 10, 12, 15, 18, 21, 23]

theorem decode_bytes : offsets.map (fun off => decode (bytes.drop off)) = instructions.map some := by
  decide +kernel

/-- Candidate program representation. Independent decoding and artifact
    binding are required to justify this address-to-instruction map. -/
def program (base : Val) : Program :=
  ⟨(offsets.zip instructions).map fun (offset, instr) => (base + BitVec.ofNat 64 offset, instr)⟩

def prefixState (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => step instructions[n]! (prefixState s n)

def executeBody (s : Cpu) : Cpu :=
  (instructions.take 9).foldl (fun st instr => step instr st) s

def execute (s : Cpu) : Cpu := step ⟨.ret, 1⟩ (executeBody s)

def writeBytes (memory : Mem) (address : Val) : List (BitVec 8) → Mem
  | [] => memory
  | byte :: rest => writeBytes (memory.write address byte) (address + 1) rest

end Quic.Put24.X86_64
