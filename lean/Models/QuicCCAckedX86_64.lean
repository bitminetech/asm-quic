import X86.Semantics
import Requirements.QuicCCAcked

namespace Quic.CCAcked.X86_64

open X86

def bytes : List UInt8 :=
  [0x48, 0x8b, 0x06, 0x48, 0x3b, 0x47, 0x10, 0x76, 0x4f, 0x48, 0x8b, 0x02,
   0x4c, 0x8b, 0x07, 0x4c, 0x3b, 0x47, 0x08, 0x72, 0x3b, 0x4d, 0x85, 0xc0,
   0x74, 0x41, 0xbe, 0xb0, 0x04, 0x00, 0x00, 0x48, 0xf7, 0xe6, 0x72, 0x37,
   0xb9, 0x40, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x83, 0xe9, 0x01, 0x48, 0xd1,
   0xe6, 0x49, 0x89, 0xc1, 0x49, 0xd3, 0xe9, 0x4d, 0x39, 0xc1, 0x72, 0x0d,
   0x4d, 0x89, 0xc1, 0x49, 0xd3, 0xe1, 0x4c, 0x29, 0xc8, 0x48, 0x83, 0xc6,
   0x01, 0x85, 0xc9, 0x75, 0xde, 0x48, 0x89, 0xf0, 0x4c, 0x01, 0xc0, 0x72,
   0x06, 0x48, 0x89, 0x07, 0x31, 0xc0, 0xc3, 0xb8, 0x02, 0x00, 0x00, 0x00,
   0xc3]

/-- Decoder restricted to the encodings in this linked image. -/
def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x06 :: _ => some ⟨.mov .q (.reg .rax) (.mem { base := some .rsi }), 3⟩
  | 0x48 :: 0x3b :: 0x47 :: 0x10 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.mem { base := some .rdi, disp := 16 }), 4⟩
  | 0x76 :: 0x4f :: _ => some ⟨.jcc .be 79, 2⟩
  | 0x48 :: 0x8b :: 0x02 :: _ => some ⟨.mov .q (.reg .rax) (.mem { base := some .rdx }), 3⟩
  | 0x4c :: 0x8b :: 0x07 :: _ => some ⟨.mov .q (.reg .r8) (.mem { base := some .rdi }), 3⟩
  | 0x4c :: 0x3b :: 0x47 :: 0x08 :: _ => some ⟨.bin .cmp .q (.reg .r8) (.mem { base := some .rdi, disp := 8 }), 4⟩
  | 0x72 :: 0x3b :: _ => some ⟨.jcc .b 59, 2⟩
  | 0x4d :: 0x85 :: 0xc0 :: _ => some ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩
  | 0x74 :: 0x41 :: _ => some ⟨.jcc .e 65, 2⟩
  | 0xbe :: 0xb0 :: 0x04 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rsi) (.imm 1200), 5⟩
  | 0x48 :: 0xf7 :: 0xe6 :: _ => some ⟨.muldiv .mul .q (.reg .rsi), 3⟩
  | 0x72 :: 0x37 :: _ => some ⟨.jcc .b 55, 2⟩
  | 0xb9 :: 0x40 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rcx) (.imm 64), 5⟩
  | 0x31 :: 0xf6 :: _ => some ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩
  | 0x83 :: 0xe9 :: 0x01 :: _ => some ⟨.bin .sub .d (.reg .rcx) (.imm 1), 3⟩
  | 0x48 :: 0xd1 :: 0xe6 :: _ => some ⟨.shift .shl .q (.reg .rsi) (.imm8 1), 3⟩
  | 0x49 :: 0x89 :: 0xc1 :: _ => some ⟨.mov .q (.reg .r9) (.reg .rax), 3⟩
  | 0x49 :: 0xd3 :: 0xe9 :: _ => some ⟨.shift .shr .q (.reg .r9) .cl, 3⟩
  | 0x4d :: 0x39 :: 0xc1 :: _ => some ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩
  | 0x72 :: 0x0d :: _ => some ⟨.jcc .b 13, 2⟩
  | 0x4d :: 0x89 :: 0xc1 :: _ => some ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩
  | 0x49 :: 0xd3 :: 0xe1 :: _ => some ⟨.shift .shl .q (.reg .r9) .cl, 3⟩
  | 0x4c :: 0x29 :: 0xc8 :: _ => some ⟨.bin .sub .q (.reg .rax) (.reg .r9), 3⟩
  | 0x48 :: 0x83 :: 0xc6 :: 0x01 :: _ => some ⟨.bin .add .q (.reg .rsi) (.imm 1), 4⟩
  | 0x85 :: 0xc9 :: _ => some ⟨.bin .test .d (.reg .rcx) (.reg .rcx), 2⟩
  | 0x75 :: 0xde :: _ => some ⟨.jcc .ne (-34), 2⟩
  | 0x48 :: 0x89 :: 0xf0 :: _ => some ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩
  | 0x4c :: 0x01 :: 0xc0 :: _ => some ⟨.bin .add .q (.reg .rax) (.reg .r8), 3⟩
  | 0x72 :: 0x06 :: _ => some ⟨.jcc .b 6, 2⟩
  | 0x48 :: 0x89 :: 0x07 :: _ => some ⟨.mov .q (.mem { base := some .rdi }) (.reg .rax), 3⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | 0xb8 :: 0x02 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 2), 5⟩
  | _ => none

def memoryImage (base : Word) (m : Mem) : List UInt8 :=
  (List.range bytes.length).map fun i => UInt8.ofBitVec (m.read (relativeAddress base i))

def fetch (base : Word) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop (s.rip - base).toNat)

def observe (s : Cpu) (i : Instr) : TraceEvent :=
  let next := s.rip + BitVec.ofNat 64 i.len
  (s.rip,
    match i.op with
    | .mov .q _ (.mem a) | .bin .cmp .q _ (.mem a) => some (a.addr s next, 8)
    | .ret => some (s.regs.rsp, 8)
    | _ => none,
    match i.op with
    | .mov .q (.mem a) _ => some (a.addr s next, 8)
    | _ => none)

inductive Fetched (base : Word) : Cpu → List TraceEvent → Cpu → Prop where
  | done (s : Cpu) : Fetched base s [] s
  | next {s u : Cpu} {i : Instr} {trace : List TraceEvent}
      (running : s.ms = none) (instruction : fetch base s = some i)
      (remaining : Fetched base (step i s) trace u) :
      Fetched base s (observe s i :: trace) u

end Quic.CCAcked.X86_64
