import X86.Semantics

namespace Quic.Put16.X86_64
open X86

/-- Bytes observed in the Linux x86-64 object. Final executable binding and
restricted decoder correspondence are separate obligations. -/
def bytes : List UInt8 :=
  [0x8b, 0x0f, 0x66, 0xc1, 0xc1, 0x08, 0x66, 0x89, 0x0e, 0x31, 0xc0, 0xc3]

def decode : List UInt8 → Option Instr
  | 0x8b :: 0x0f :: _ => some ⟨.mov .d (.reg .rcx) (.mem {base := some .rdi}), 2⟩
  | 0x66 :: 0xc1 :: 0xc1 :: 0x08 :: _ => some ⟨.rot .rol .w (.reg .rcx) (.imm8 8), 4⟩
  | 0x66 :: 0x89 :: 0x0e :: _ => some ⟨.mov .w (.mem {base := some .rsi}) (.reg .rcx), 3⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def instructions : List Instr :=
  [⟨.mov .d (.reg .rcx) (.mem {base := some .rdi}), 2⟩,
   ⟨.rot .rol .w (.reg .rcx) (.imm8 8), 4⟩,
   ⟨.mov .w (.mem {base := some .rsi}) (.reg .rcx), 3⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat := [0, 2, 6, 9, 11]

def executeBody (s : Cpu) : Cpu :=
  (instructions.take 4).foldl (fun state instr => step instr state) s

def execute (s : Cpu) : Cpu := instructions.foldl (fun state instr => step instr state) s

/-- Scoped byte fetch; decoder correspondence to x86 machine decoding remains trusted. -/
def memoryImage (base : Val) (memory : Mem) : List UInt8 :=
  (List.range bytes.length).map (fun i =>
    UInt8.ofBitVec (memory.read (base + BitVec.ofNat 64 i)))

def fetch (base : Val) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop ((s.rip - base).toNat))

def executePrefix (n : Nat) (s : Cpu) : Cpu :=
  (instructions.take n).foldl (fun state instruction => step instruction state) s

def runFetched (base : Val) (s : Cpu) : Nat → Option Cpu
  | 0 => some s
  | n + 1 => do
      let state ← runFetched base s n
      let instruction ← fetch base state
      pure (step instruction state)

end Quic.Put16.X86_64
