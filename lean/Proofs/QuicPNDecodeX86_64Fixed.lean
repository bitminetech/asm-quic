import Models.QuicPNDecodeX86_64Fixed

namespace Quic.PNDecode.X86_64Fixed
open X86

private def ops : List Instr :=
  [⟨.mov .q (.reg .r8) (.reg .rcx), 3⟩,
   ⟨.mov .q (.reg .rdi) (.mem { base := some .rdi }), 3⟩,
   ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi }), 3⟩,
   ⟨.mov .q (.reg .rdx) (.mem { base := some .rdx }), 3⟩,
   ⟨.bin .add .q (.reg .rdx) (.imm 1), 4⟩,
   ⟨.mov .q (.reg .rsi) (.imm 4611686018427387904), 10⟩,
   ⟨.mov .d (.reg .r9) (.imm 1), 6⟩,
   ⟨.shift .shl .q (.reg .r9) .cl, 3⟩,
   ⟨.mov .q (.reg .r11) (.reg .rdx), 3⟩,
   ⟨.shift .shr .q (.reg .r11) .cl, 3⟩,
   ⟨.shift .shl .q (.reg .r11) .cl, 3⟩,
   ⟨.bin .add .q (.reg .r11) (.reg .rdi), 3⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.bin .cmp .q (.reg .rdi) (.reg .r9), 3⟩,
   ⟨.setcc .ae (.reg .rax), 3⟩,
   ⟨.mov .d (.reg .rdi) (.reg .rax), 2⟩,
   ⟨.lea .q .rax { base := some .rcx, disp := -8 }, 4⟩,
   ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩,
   ⟨.bin .test .q (.reg .rax) (.imm (-25)), 6⟩,
   ⟨.setcc .ne (.reg .rcx), 3⟩,
   ⟨.bin .cmp .q (.reg .rdx) (.reg .rsi), 3⟩,
   ⟨.setcc .a (.reg .rax), 3⟩,
   ⟨.bin .or .b (.reg .rcx) (.reg .rax), 2⟩,
   ⟨.mov .q (.reg .r10) (.reg .r9), 3⟩,
   ⟨.shift .shr .q (.reg .r10) (.imm8 1), 3⟩,
   ⟨.mov .q (.reg .rax) (.reg .r11), 3⟩,
   ⟨.bin .sub .q (.reg .rax) (.reg .r9), 3⟩,
   ⟨.cmov .b .q .rax (.reg .r11), 4⟩,
   ⟨.bin .add .q (.reg .r10) (.reg .rdx), 3⟩,
   ⟨.bin .cmp .q (.reg .r11) (.reg .r10), 3⟩,
   ⟨.cmov .be .q .rax (.reg .r11), 4⟩,
   ⟨.lea .q .r10 { base := some .r11, index := some .r9 }, 4⟩,
   ⟨.bin .sub .q (.reg .rsi) (.reg .r9), 3⟩,
   ⟨.bin .cmp .q (.reg .r11) (.reg .rsi), 3⟩,
   ⟨.cmov .ae .q .r10 (.reg .rax), 4⟩,
   ⟨.bin .add .q (.reg .rsi) (.reg .r9), 3⟩,
   ⟨.shift .shr .q (.reg .r9) (.imm8 1), 3⟩,
   ⟨.bin .add .q (.reg .r9) (.reg .r11), 3⟩,
   ⟨.bin .cmp .q (.reg .r9) (.reg .rdx), 3⟩,
   ⟨.cmov .be .q .rax (.reg .r10), 4⟩,
   ⟨.bin .cmp .q (.reg .rax) (.reg .rsi), 3⟩,
   ⟨.setcc .ae (.reg .rdx), 3⟩,
   ⟨.bin .or .b (.reg .rdi) (.reg .rdx), 3⟩,
   ⟨.mov .d (.reg .rdi) (.imm 0), 5⟩,
   ⟨.mov .d (.reg .rsi) (.imm 3), 5⟩,
   ⟨.cmov .ne .d .rdi (.reg .rsi), 3⟩,
   ⟨.bin .test .b (.reg .rcx) (.reg .rcx), 2⟩,
   ⟨.mov .d (.reg .rsi) (.imm 2), 5⟩,
   ⟨.cmov .ne .d .rdi (.reg .rsi), 3⟩,
   ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩,
   ⟨.bin .test .d (.reg .rdi) (.reg .rdi), 2⟩,
   ⟨.cmov .ne .q .rax (.reg .rsi), 4⟩,
   ⟨.mov .q (.mem { base := some .r8 }) (.reg .rax), 3⟩,
   ⟨.mov .d (.reg .rax) (.reg .rdi), 2⟩,
   ⟨.ret, 1⟩]

theorem decodedImage : sites.map (fun off => decodeInstruction (byteImage.drop off)) =
    ops.map some := by decide +kernel

theorem offsetsCoverImage :
    (ops.map Instr.len).scanl Nat.add 0 = sites ++ [byteImage.length] := by decide +kernel

end Quic.PNDecode.X86_64Fixed
