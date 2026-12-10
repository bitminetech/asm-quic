import Requirements.QuicVgetX86_64
import Proofs.QuicVgetReference

namespace Quic.Vget.X86_64
open X86

/-- Scoped x86 instruction table transcribed from the exact linked symbol. -/
def instructions : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩,
   ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,
   ⟨.jcc .e 63, 2⟩,
   ⟨.movx .zero .d .b .rcx (.mem {base := some .rdi}), 3⟩,
   ⟨.mov .d (.reg .r9) (.reg .rcx), 3⟩,
   ⟨.shift .shr .d (.reg .rcx) (.imm8 6), 3⟩,
   ⟨.mov .d (.reg .r8) (.imm 1), 6⟩,
   ⟨.shift .shl .q (.reg .r8) .cl, 3⟩,
   ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩,
   ⟨.jcc .b 40, 2⟩,
   ⟨.mov .q (.mem {base := some .rdx}) (.reg .r8), 3⟩,
   ⟨.bin .and .d (.reg .r9) (.imm 63), 4⟩,
   ⟨.mov .d (.reg .rax) (.imm 1), 5⟩,
   ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩,
   ⟨.jcc .ae 16, 2⟩,
   ⟨.shift .shl .q (.reg .r9) (.imm8 8), 4⟩,
   ⟨.movx .zero .d .b .rcx (.mem {base := some .rdi, index := some .rax}), 4⟩,
   ⟨.bin .or .q (.reg .r9) (.reg .rcx), 3⟩,
   ⟨.un .inc .q (.reg .rax), 3⟩,
   ⟨.jmp (.rel (-21)), 2⟩,
   ⟨.mov .q (.mem {base := some .rdx, disp := 8}) (.reg .r9), 4⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.ret, 1⟩,
   ⟨.mov .d (.reg .rax) (.imm 2), 5⟩,
   ⟨.ret, 1⟩]

theorem decode_image : offsets.map (fun off => decode (bytes.drop off)) = instructions.map some := by
  decide +kernel

theorem image_partition : (instructions.map Instr.len).scanl Nat.add 0 = offsets ++ [bytes.length] := by
  decide +kernel

#print axioms decode_image
#print axioms image_partition
end Quic.Vget.X86_64
