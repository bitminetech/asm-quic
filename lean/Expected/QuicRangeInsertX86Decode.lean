import Models.QuicRangeInsertX86_64

namespace Quic.RangeInsert.X86_64
open X86

def instructions : List Instr :=
  [⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := 72 }), 4⟩,
   ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩,
   ⟨.bin .cmp .q (.reg .r8) (.imm 12), 4⟩,
   ⟨.jcc .a 87, 2⟩,
   ⟨.bin .cmp .q (.reg .rsi) (.reg .r8), 3⟩,
   ⟨.jcc .a 82, 2⟩,
   ⟨.bin .cmp .q (.reg .rsi) (.imm 12), 4⟩,
   ⟨.jcc .e 73, 2⟩,
   ⟨.bin .cmp .q (.reg .r8) (.imm 12), 4⟩,
   ⟨.jcc .b 3, 2⟩,
   ⟨.un .dec .q (.reg .r8), 3⟩,
   ⟨.mov .q (.reg .rdx) (.mem { base := some .rdx }), 3⟩,
   ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩,
   ⟨.bin .cmp .q (.reg .r9) (.reg .rsi), 3⟩,
   ⟨.jcc .be 31, 2⟩,
   ⟨.mov .q (.reg .rax) (.reg .r9), 3⟩,
   ⟨.shift .shl .q (.reg .rax) (.imm8 4), 4⟩,
   ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩,
   ⟨.mov .q (.reg .r10) (.mem { base := some .rax, disp := 64 }), 4⟩,
   ⟨.mov .q (.reg .r11) (.mem { base := some .rax, disp := 72 }), 4⟩,
   ⟨.mov .q (.mem { base := some .rax, disp := 80 }) (.reg .r10), 4⟩,
   ⟨.mov .q (.mem { base := some .rax, disp := 88 }) (.reg .r11), 4⟩,
   ⟨.un .dec .q (.reg .r9), 3⟩,
   ⟨.jmp (.rel (-36)), 2⟩,
   ⟨.shift .shl .q (.reg .rsi) (.imm8 4), 4⟩,
   ⟨.bin .add .q (.reg .rsi) (.reg .rdi), 3⟩,
   ⟨.mov .q (.mem { base := some .rsi, disp := 80 }) (.reg .rdx), 4⟩,
   ⟨.mov .q (.mem { base := some .rsi, disp := 88 }) (.reg .rdx), 4⟩,
   ⟨.un .inc .q (.reg .r8), 3⟩,
   ⟨.mov .q (.mem { base := some .rdi, disp := 72 }) (.reg .r8), 4⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.ret, 1⟩,
   ⟨.mov .d (.reg .rax) (.imm 2), 5⟩,
   ⟨.ret, 1⟩]

def DecodeExpected : Prop := offsets.map (fun offset => decode (image.drop offset)) =
  instructions.map some

def PartitionExpected : Prop :=
  (instructions.map Instr.len).scanl Nat.add 0 = offsets ++ [image.length]

def FetchExpected : Prop :=
  ∀ (base : Val) (s : Cpu), HasImage base s.mem → ∀ i : Fin offsets.length,
    s.rip = addr base offsets[i.val] →
    fetch base s = some (instructions[i.val]'(by exact i.isLt))

end Quic.RangeInsert.X86_64
