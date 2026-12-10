import X86.Semantics

namespace Quic.MaskHeader.X86_64
open X86

/-- Exact linked x86-64 leaf bytes, with the trailing alignment byte excluded. -/
def byteImage : List UInt8 :=
  [0x4c, 0x8b, 0x07, 0x48, 0x8b, 0x0e, 0xc1, 0xe1, 0x03, 0xb8, 0x01, 0x00,
   0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x83, 0xe8, 0x01, 0x48, 0xc1, 0xe0,
   0x08, 0x45, 0x89, 0xc1, 0x41, 0xc1, 0xe9, 0x03, 0x41, 0x83, 0xe1, 0x10,
   0x41, 0x83, 0xf1, 0x1f, 0x4c, 0x09, 0xc8, 0x48, 0x23, 0x02, 0x4c, 0x31,
   0xc0, 0x48, 0x89, 0x07, 0x31, 0xc0, 0xc3]

def sites : List Nat :=
  [0, 3, 6, 9, 14, 17, 21, 25, 28, 32, 36, 40, 43, 46, 49, 52, 54]

def decodeInstruction : List UInt8 → Option Instr
  | 0x4c :: 0x8b :: 0x07 :: _ => some ⟨.mov .q (.reg .r8) (.mem { base := some .rdi }), 3⟩
  | 0x48 :: 0x8b :: 0x0e :: _ => some ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi }), 3⟩
  | 0xc1 :: 0xe1 :: 0x03 :: _ => some ⟨.shift .shl .d (.reg .rcx) (.imm8 3), 3⟩
  | 0xb8 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
  | 0x48 :: 0xd3 :: 0xe0 :: _ => some ⟨.shift .shl .q (.reg .rax) .cl, 3⟩
  | 0x48 :: 0x83 :: 0xe8 :: 0x01 :: _ => some ⟨.bin .sub .q (.reg .rax) (.imm 1), 4⟩
  | 0x48 :: 0xc1 :: 0xe0 :: 0x08 :: _ => some ⟨.shift .shl .q (.reg .rax) (.imm8 8), 4⟩
  | 0x45 :: 0x89 :: 0xc1 :: _ => some ⟨.mov .d (.reg .r9) (.reg .r8), 3⟩
  | 0x41 :: 0xc1 :: 0xe9 :: 0x03 :: _ => some ⟨.shift .shr .d (.reg .r9) (.imm8 3), 4⟩
  | 0x41 :: 0x83 :: 0xe1 :: 0x10 :: _ => some ⟨.bin .and .d (.reg .r9) (.imm 16), 4⟩
  | 0x41 :: 0x83 :: 0xf1 :: 0x1f :: _ => some ⟨.bin .xor .d (.reg .r9) (.imm 31), 4⟩
  | 0x4c :: 0x09 :: 0xc8 :: _ => some ⟨.bin .or .q (.reg .rax) (.reg .r9), 3⟩
  | 0x48 :: 0x23 :: 0x02 :: _ => some ⟨.bin .and .q (.reg .rax) (.mem { base := some .rdx }), 3⟩
  | 0x4c :: 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .q (.reg .rax) (.reg .r8), 3⟩
  | 0x48 :: 0x89 :: 0x07 :: _ => some ⟨.mov .q (.mem { base := some .rdi }) (.reg .rax), 3⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def memoryImage (base : Val) (memory : Mem) : List UInt8 :=
  (List.range byteImage.length).map (fun i => UInt8.ofBitVec (memory.read (base + BitVec.ofNat 64 i)))

def fetch (base : Val) (s : Cpu) : Option Instr :=
  decodeInstruction ((memoryImage base s.mem).drop ((s.rip - base).toNat))

abbrev Event := Val × Option (Val × Nat) × Option (Val × Nat)

def observe (i : Instr) (s : Cpu) : Event :=
  let next := s.rip + BitVec.ofNat 64 i.len
  (s.rip,
    match i.op with
    | .mov size _ (.mem ea)
    | .bin _ size _ (.mem ea) => some (ea.addr s next, size.bytes)
    | .ret => some (s.regs.rsp, 8)
    | _ => none,
    match i.op with
    | .mov size (.mem ea) _ => some (ea.addr s next, size.bytes)
    | _ => none)

inductive Fetched (base : Val) : Cpu → List Event → Cpu → Prop where
  | done (s : Cpu) : Fetched base s [] s
  | next {s t : Cpu} {instruction : Instr} {rest : List Event}
      (running : s.ms = none)
      (decoded : fetch base s = some instruction)
      (tail : Fetched base (step instruction s) rest t) :
      Fetched base s (observe instruction s :: rest) t

end Quic.MaskHeader.X86_64
