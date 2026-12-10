import X86.Semantics
import Requirements.QuicVget

namespace Quic.Vget.X86_64

open X86

/-- Frozen linked leaf bytes, without trailing section alignment. -/
def bytes : List UInt8 :=
  [0x48, 0x8b, 0x06, 0x48, 0x85, 0xc0, 0x74, 0x3f, 0x0f, 0xb6, 0x0f, 0x41,
   0x89, 0xc9, 0xc1, 0xe9, 0x06, 0x41, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x49,
   0xd3, 0xe0, 0x4c, 0x39, 0xc0, 0x72, 0x28, 0x4c, 0x89, 0x02, 0x41, 0x83,
   0xe1, 0x3f, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x4c, 0x39, 0xc0, 0x73, 0x10,
   0x49, 0xc1, 0xe1, 0x08, 0x0f, 0xb6, 0x0c, 0x07, 0x49, 0x09, 0xc9, 0x48,
   0xff, 0xc0, 0xeb, 0xeb, 0x4c, 0x89, 0x4a, 0x08, 0x31, 0xc0, 0xc3, 0xb8,
   0x02, 0x00, 0x00, 0x00, 0xc3]

def offsets : List Nat := [0, 3, 6, 8, 11, 14, 17, 23, 26, 29, 31, 34, 38, 43, 46, 48, 52, 56, 59, 62, 64, 68, 70, 71, 76]

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x06 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩
  | 0x48 :: 0x85 :: 0xc0 :: _ => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | 0x74 :: 0x3f :: _ => some ⟨.jcc .e 63, 2⟩
  | 0x0f :: 0xb6 :: 0x0f :: _ => some ⟨.movx .zero .d .b .rcx (.mem {base := some .rdi}), 3⟩
  | 0x41 :: 0x89 :: 0xc9 :: _ => some ⟨.mov .d (.reg .r9) (.reg .rcx), 3⟩
  | 0xc1 :: 0xe9 :: 0x06 :: _ => some ⟨.shift .shr .d (.reg .rcx) (.imm8 6), 3⟩
  | 0x41 :: 0xb8 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .r8) (.imm 1), 6⟩
  | 0x49 :: 0xd3 :: 0xe0 :: _ => some ⟨.shift .shl .q (.reg .r8) .cl, 3⟩
  | 0x4c :: 0x39 :: 0xc0 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩
  | 0x72 :: 0x28 :: _ => some ⟨.jcc .b 40, 2⟩
  | 0x4c :: 0x89 :: 0x02 :: _ => some ⟨.mov .q (.mem {base := some .rdx}) (.reg .r8), 3⟩
  | 0x41 :: 0x83 :: 0xe1 :: 0x3f :: _ => some ⟨.bin .and .d (.reg .r9) (.imm 63), 4⟩
  | 0xb8 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
  | 0x73 :: 0x10 :: _ => some ⟨.jcc .ae 16, 2⟩
  | 0x49 :: 0xc1 :: 0xe1 :: 0x08 :: _ => some ⟨.shift .shl .q (.reg .r9) (.imm8 8), 4⟩
  | 0x0f :: 0xb6 :: 0x0c :: 0x07 :: _ => some ⟨.movx .zero .d .b .rcx (.mem {base := some .rdi, index := some .rax}), 4⟩
  | 0x49 :: 0x09 :: 0xc9 :: _ => some ⟨.bin .or .q (.reg .r9) (.reg .rcx), 3⟩
  | 0x48 :: 0xff :: 0xc0 :: _ => some ⟨.un .inc .q (.reg .rax), 3⟩
  | 0xeb :: 0xeb :: _ => some ⟨.jmp (.rel (-21)), 2⟩
  | 0x4c :: 0x89 :: 0x4a :: 0x08 :: _ => some ⟨.mov .q (.mem {base := some .rdx, disp := 8}) (.reg .r9), 4⟩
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
    | .mov .q _ (.mem a) | .bin .cmp .q (.mem a) _ => some (a.addr s next, 8)
    | .movx .zero .d .b _ (.mem a) => some (a.addr s next, 1)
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

end Quic.Vget.X86_64
