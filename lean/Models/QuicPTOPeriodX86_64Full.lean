import Models.QuicPTOPeriodX86_64Invalid

namespace Quic.PTOPeriod.X86_64
open X86

def decodeFull : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x36 :: _ => some ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩
  | 0x48 :: 0x83 :: 0xfe :: 0x02 :: _ => some ⟨.bin .cmp .q (.reg .rsi) (.imm 2), 4⟩
  | 0x77 :: 0x64 :: _ => some ⟨.jcc .a 100, 2⟩
  | 0xb8 :: 0x02 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 2), 5⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | 0x48 :: 0x8b :: 0x87 :: 0xe8 :: 0x08 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 2280}), 7⟩
  | 0x49 :: 0x89 :: 0xc0 :: _ => some ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩
  | 0x49 :: 0xc1 :: 0xe8 :: 0x3e :: _ => some ⟨.shift .shr .q (.reg .r8) (.imm8 62), 4⟩
  | 0x75 :: 0x54 :: _ => some ⟨.jcc .ne 84, 2⟩
  | 0x48 :: 0xc1 :: 0xe0 :: 0x02 :: _ => some ⟨.shift .shl .q (.reg .rax) (.imm8 2), 4⟩
  | 0x41 :: 0xb8 :: 0xe8 :: 0x03 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .r8) (.imm 1000), 6⟩
  | 0x4c :: 0x39 :: 0xc0 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩
  | 0x49 :: 0x0f :: 0x42 :: 0xc0 :: _ => some ⟨.cmov .b .q .rax (.reg .r8), 4⟩
  | 0x48 :: 0x03 :: 0x87 :: 0xe0 :: 0x08 :: 0x00 :: 0x00 :: _ => some ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi, disp := 2272}), 7⟩
  | 0x72 :: 0x3a :: _ => some ⟨.jcc .b 58, 2⟩
  | 0x75 :: 0x09 :: _ => some ⟨.jcc .ne 9, 2⟩
  | 0x48 :: 0x03 :: 0x87 :: 0x30 :: 0x08 :: 0x00 :: 0x00 :: _ => some ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi, disp := 2096}), 7⟩
  | 0x72 :: 0x2b :: _ => some ⟨.jcc .b 43, 2⟩
  | 0x48 :: 0x8b :: 0x8f :: 0xf8 :: 0x08 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 2296}), 7⟩
  | 0x41 :: 0xb8 :: 0x10 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .r8) (.imm 16), 6⟩
  | 0x4c :: 0x39 :: 0xc1 :: _ => some ⟨.bin .cmp .q (.reg .rcx) (.reg .r8), 3⟩
  | 0x49 :: 0x0f :: 0x47 :: 0xc8 :: _ => some ⟨.cmov .a .q .rcx (.reg .r8), 4⟩
  | 0x48 :: 0xd3 :: 0xe0 :: _ => some ⟨.shift .shl .q (.reg .rax) .cl, 3⟩
  | 0x49 :: 0x89 :: 0xc1 :: _ => some ⟨.mov .q (.reg .r9) (.reg .rax), 3⟩
  | 0x49 :: 0xd3 :: 0xe9 :: _ => some ⟨.shift .shr .q (.reg .r9) .cl, 3⟩
  | 0x4d :: 0x39 :: 0xc1 :: _ => some ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩
  | 0x75 :: 0x06 :: _ => some ⟨.jcc .ne 6, 2⟩
  | 0x48 :: 0x89 :: 0x02 :: _ => some ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | _ => none

def fetchFull (base : Val) (s : Cpu) : Option Instr :=
  decodeFull ((memoryImage base s.mem).drop ((s.rip - base).toNat))

inductive FetchedFull (base : Val) : Cpu → List Event → Cpu → Prop where
  | done (s : Cpu) : FetchedFull base s [] s
  | next {s t : Cpu} {instruction : Instr} {rest : List Event}
      (running : s.ms = none)
      (decoded : fetchFull base s = some instruction)
      (tail : FetchedFull base (step instruction s) rest t) :
      FetchedFull base s (observe instruction s :: rest) t

end Quic.PTOPeriod.X86_64
