import X86.Semantics
import Expected.QuicDetectLossArtifact

namespace Quic.DetectLoss.X86_64

open X86
open Expected (MachineEvent Word)

/-- The decoder covers the instruction forms present in the sealed image.
Execution uses the pinned x86 semantics after decoding. -/
def decode : List UInt8 → Option Instr
  | 0x53 :: _ => some ⟨.push .q (.reg .rbx), 1⟩
  | 0x55 :: _ => some ⟨.push .q (.reg .rbp), 1⟩
  | 0x41 :: 0x54 :: _ => some ⟨.push .q (.reg .r12), 2⟩
  | 0x41 :: 0x55 :: _ => some ⟨.push .q (.reg .r13), 2⟩
  | 0x41 :: 0x56 :: _ => some ⟨.push .q (.reg .r14), 2⟩
  | 0x41 :: 0x57 :: _ => some ⟨.push .q (.reg .r15), 2⟩
  | 0x48 :: 0x83 :: 0xec :: 0x78 :: _ => some ⟨.bin .sub .q (.reg .rsp) (.imm 120), 4⟩
  | 0x49 :: 0x89 :: 0xff :: _ => some ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩
  | 0x48 :: 0x8b :: 0x1e :: _ => some ⟨.mov .q (.reg .rbx) (.mem { base := some .rsi }), 3⟩
  | 0x4c :: 0x01 :: 0xfb :: _ => some ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩
  | 0x48 :: 0x8b :: 0x6e :: 0x08 :: _ => some ⟨.mov .q (.reg .rbp) (.mem { base := some .rsi, disp := 8 }), 4⟩
  | 0x48 :: 0x83 :: 0xfd :: 0x02 :: _ => some ⟨.bin .cmp .q (.reg .rbp) (.imm 2), 4⟩
  | 0x0f :: 0x87 :: 0x6d :: 0x02 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .a 621, 6⟩
  | 0x48 :: 0x89 :: 0xee :: _ => some ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩
  | 0x48 :: 0x89 :: 0x74 :: 0x24 :: 0x30 :: _ => some ⟨.mov .q (.mem { base := some .rsp, disp := 48 }) (.reg .rsi), 5⟩
  | 0x48 :: 0x8d :: 0x7c :: 0x24 :: 0x30 :: _ => some ⟨.lea .q .rdi { base := some .rsp, disp := 48 }, 5⟩
  | 0x48 :: 0x8d :: 0x74 :: 0x24 :: 0x38 :: _ => some ⟨.lea .q .rsi { base := some .rsp, disp := 56 }, 5⟩
  | 0xe8 :: 0x84 :: 0xef :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-4220)), 5⟩
  | 0x48 :: 0x8b :: 0x44 :: 0x24 :: 0x38 :: _ => some ⟨.mov .q (.reg .rax) (.mem { base := some .rsp, disp := 56 }), 5⟩
  | 0x48 :: 0x8d :: 0x04 :: 0x03 :: _ => some ⟨.lea .q .rax { base := some .rbx, index := some .rax }, 4⟩
  | 0x49 :: 0x89 :: 0xc4 :: _ => some ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩
  | 0x49 :: 0xc7 :: 0x44 :: 0x24 :: 0x38 :: 0xff :: 0xff :: 0xff :: 0xff :: _ => some ⟨.mov .q (.mem { base := some .r12, disp := 56 }) (.imm (-1)), 9⟩
  | 0x49 :: 0x8b :: 0x44 :: 0x24 :: 0x10 :: _ => some ⟨.mov .q (.reg .rax) (.mem { base := some .r12, disp := 16 }), 5⟩
  | 0x48 :: 0x89 :: 0x44 :: 0x24 :: 0x10 :: _ => some ⟨.mov .q (.mem { base := some .rsp, disp := 16 }) (.reg .rax), 5⟩
  | 0x48 :: 0x83 :: 0xf8 :: 0xff :: _ => some ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩
  | 0x0f :: 0x84 :: 0x29 :: 0x02 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .e 553, 6⟩
  | 0x48 :: 0x8b :: 0x83 :: 0xd0 :: 0x08 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.reg .rax) (.mem { base := some .rbx, disp := 2256 }), 7⟩
  | 0x48 :: 0x8b :: 0x8b :: 0xe0 :: 0x08 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.reg .rcx) (.mem { base := some .rbx, disp := 2272 }), 7⟩
  | 0x48 :: 0x39 :: 0xc8 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩
  | 0x77 :: 0x03 :: _ => some ⟨.jcc .a 3, 2⟩
  | 0x48 :: 0x89 :: 0xc8 :: _ => some ⟨.mov .q (.reg .rax) (.reg .rcx), 3⟩
  | 0x49 :: 0x89 :: 0xc5 :: _ => some ⟨.mov .q (.reg .r13) (.reg .rax), 3⟩
  | 0x49 :: 0xc1 :: 0xed :: 0x03 :: _ => some ⟨.shift .shr .q (.reg .r13) (.imm8 3), 4⟩
  | 0x49 :: 0x01 :: 0xc5 :: _ => some ⟨.bin .add .q (.reg .r13) (.reg .rax), 3⟩
  | 0x73 :: 0x09 :: _ => some ⟨.jcc .ae 9, 2⟩
  | 0x49 :: 0xc7 :: 0xc5 :: 0xff :: 0xff :: 0xff :: 0xff :: _ => some ⟨.mov .q (.reg .r13) (.imm (-1)), 7⟩
  | 0xeb :: 0x1b :: _ => some ⟨.jmp (.rel 27), 2⟩
  | 0x49 :: 0x81 :: 0xfd :: 0xe8 :: 0x03 :: 0x00 :: 0x00 :: _ => some ⟨.bin .cmp .q (.reg .r13) (.imm 1000), 7⟩
  | 0x77 :: 0x06 :: _ => some ⟨.jcc .a 6, 2⟩
  | 0x41 :: 0xbd :: 0xe8 :: 0x03 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .r13) (.imm 1000), 6⟩
  | 0x49 :: 0x8b :: 0x87 :: 0xd0 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.reg .rax) (.mem { base := some .r15, disp := 208 }), 7⟩
  | 0x4c :: 0x29 :: 0xe8 :: _ => some ⟨.bin .sub .q (.reg .rax) (.reg .r13), 3⟩
  | 0x73 :: 0x07 :: _ => some ⟨.jcc .ae 7, 2⟩
  | 0x48 :: 0xc7 :: 0xc0 :: 0xff :: 0xff :: 0xff :: 0xff :: _ => some ⟨.mov .q (.reg .rax) (.imm (-1)), 7⟩
  | 0x48 :: 0x89 :: 0x04 :: 0x24 :: _ => some ⟨.mov .q (.mem { base := some .rsp }) (.reg .rax), 4⟩
  | 0x48 :: 0xc7 :: 0x44 :: 0x24 :: 0x18 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.mem { base := some .rsp, disp := 24 }) (.imm 0), 9⟩
  | 0x48 :: 0xc7 :: 0x44 :: 0x24 :: 0x08 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.mem { base := some .rsp, disp := 8 }) (.imm 0), 9⟩
  | 0x48 :: 0xc7 :: 0x44 :: 0x24 :: 0x50 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.mem { base := some .rsp, disp := 80 }) (.imm 0), 9⟩
  | 0x48 :: 0xc7 :: 0x44 :: 0x24 :: 0x58 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.mem { base := some .rsp, disp := 88 }) (.imm 0), 9⟩
  | 0x48 :: 0xc7 :: 0x44 :: 0x24 :: 0x60 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.mem { base := some .rsp, disp := 96 }) (.imm 0), 9⟩
  | 0x48 :: 0xc7 :: 0x44 :: 0x24 :: 0x48 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.mem { base := some .rsp, disp := 72 }) (.imm 0), 9⟩
  | 0x48 :: 0x83 :: 0xbb :: 0xa8 :: 0x08 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.bin .cmp .q (.mem { base := some .rbx, disp := 2216 }) (.imm 0), 8⟩
  | 0x0f :: 0x84 :: 0x63 :: 0x01 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .e 355, 6⟩
  | 0x48 :: 0x8b :: 0x83 :: 0x98 :: 0x08 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.reg .rax) (.mem { base := some .rbx, disp := 2200 }), 7⟩
  | 0x48 :: 0xc1 :: 0xe0 :: 0x07 :: _ => some ⟨.shift .shl .q (.reg .rax) (.imm8 7), 4⟩
  | 0x48 :: 0x03 :: 0x83 :: 0x90 :: 0x08 :: 0x00 :: 0x00 :: _ => some ⟨.bin .add .q (.reg .rax) (.mem { base := some .rbx, disp := 2192 }), 7⟩
  | 0x4c :: 0x01 :: 0xf8 :: _ => some ⟨.bin .add .q (.reg .rax) (.reg .r15), 3⟩
  | 0x48 :: 0x8b :: 0x48 :: 0x10 :: _ => some ⟨.mov .q (.reg .rcx) (.mem { base := some .rax, disp := 16 }), 4⟩
  | 0x48 :: 0x89 :: 0x4c :: 0x24 :: 0x48 :: _ => some ⟨.mov .q (.mem { base := some .rsp, disp := 72 }) (.reg .rcx), 5⟩
  | 0x48 :: 0x8b :: 0x00 :: _ => some ⟨.mov .q (.reg .rax) (.mem { base := some .rax }), 3⟩
  | 0x48 :: 0x89 :: 0x44 :: 0x24 :: 0x40 :: _ => some ⟨.mov .q (.mem { base := some .rsp, disp := 64 }) (.reg .rax), 5⟩
  | 0x48 :: 0x8b :: 0x7c :: 0x24 :: 0x08 :: _ => some ⟨.mov .q (.reg .rdi) (.mem { base := some .rsp, disp := 8 }), 5⟩
  | 0x48 :: 0x3b :: 0xbb :: 0xa8 :: 0x08 :: 0x00 :: 0x00 :: _ => some ⟨.bin .cmp .q (.reg .rdi) (.mem { base := some .rbx, disp := 2216 }), 7⟩
  | 0x0f :: 0x83 :: 0x28 :: 0x01 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .ae 296, 6⟩
  | 0x48 :: 0x89 :: 0x7c :: 0x24 :: 0x20 :: _ => some ⟨.mov .q (.mem { base := some .rsp, disp := 32 }) (.reg .rdi), 5⟩
  | 0x48 :: 0x89 :: 0xdf :: _ => some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
  | 0x48 :: 0x8d :: 0x74 :: 0x24 :: 0x20 :: _ => some ⟨.lea .q .rsi { base := some .rsp, disp := 32 }, 5⟩
  | 0x48 :: 0x8d :: 0x54 :: 0x24 :: 0x28 :: _ => some ⟨.lea .q .rdx { base := some .rsp, disp := 40 }, 5⟩
  | 0xe8 :: 0xc4 :: 0xf5 :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-2620)), 5⟩
  | 0x48 :: 0x8b :: 0x44 :: 0x24 :: 0x28 :: _ => some ⟨.mov .q (.reg .rax) (.mem { base := some .rsp, disp := 40 }), 5⟩
  | 0x48 :: 0xff :: 0x44 :: 0x24 :: 0x08 :: _ => some ⟨.un .inc .q (.mem { base := some .rsp, disp := 8 }), 5⟩
  | 0x48 :: 0xf7 :: 0xc1 :: 0x00 :: 0x00 :: 0x00 :: 0x01 :: _ => some ⟨.bin .test .q (.reg .rcx) (.imm 16777216), 7⟩
  | 0x74 :: 0xbd :: _ => some ⟨.jcc .e (-67), 2⟩
  | 0x48 :: 0x89 :: 0xca :: _ => some ⟨.mov .q (.reg .rdx) (.reg .rcx), 3⟩
  | 0x48 :: 0xc1 :: 0xea :: 0x10 :: _ => some ⟨.shift .shr .q (.reg .rdx) (.imm8 16), 4⟩
  | 0x81 :: 0xe2 :: 0xff :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.bin .and .d (.reg .rdx) (.imm 255), 6⟩
  | 0x48 :: 0x39 :: 0xea :: _ => some ⟨.bin .cmp .q (.reg .rdx) (.reg .rbp), 3⟩
  | 0x75 :: 0xab :: _ => some ⟨.jcc .ne (-85), 2⟩
  | 0x48 :: 0x8b :: 0x10 :: _ => some ⟨.mov .q (.reg .rdx) (.mem { base := some .rax }), 3⟩
  | 0x48 :: 0x3b :: 0x54 :: 0x24 :: 0x10 :: _ => some ⟨.bin .cmp .q (.reg .rdx) (.mem { base := some .rsp, disp := 16 }), 5⟩
  | 0x77 :: 0xa1 :: _ => some ⟨.jcc .a (-95), 2⟩
  | 0x4c :: 0x8b :: 0x40 :: 0x08 :: _ => some ⟨.mov .q (.reg .r8) (.mem { base := some .rax, disp := 8 }), 4⟩
  | 0x4c :: 0x8b :: 0x4c :: 0x24 :: 0x10 :: _ => some ⟨.mov .q (.reg .r9) (.mem { base := some .rsp, disp := 16 }), 5⟩
  | 0x49 :: 0x29 :: 0xd1 :: _ => some ⟨.bin .sub .q (.reg .r9) (.reg .rdx), 3⟩
  | 0x49 :: 0x83 :: 0xf9 :: 0x03 :: _ => some ⟨.bin .cmp .q (.reg .r9) (.imm 3), 4⟩
  | 0x73 :: 0x2b :: _ => some ⟨.jcc .ae 43, 2⟩
  | 0x48 :: 0x83 :: 0x3c :: 0x24 :: 0xff :: _ => some ⟨.bin .cmp .q (.mem { base := some .rsp }) (.imm (-1)), 5⟩
  | 0x74 :: 0x06 :: _ => some ⟨.jcc .e 6, 2⟩
  | 0x4c :: 0x3b :: 0x04 :: 0x24 :: _ => some ⟨.bin .cmp .q (.reg .r8) (.mem { base := some .rsp }), 4⟩
  | 0x76 :: 0x1e :: _ => some ⟨.jcc .be 30, 2⟩
  | 0x4d :: 0x01 :: 0xe8 :: _ => some ⟨.bin .add .q (.reg .r8) (.reg .r13), 3⟩
  | 0x0f :: 0x82 :: 0x79 :: 0xff :: 0xff :: 0xff :: _ => some ⟨.jcc .b (-135), 6⟩
  | 0x4d :: 0x3b :: 0x44 :: 0x24 :: 0x38 :: _ => some ⟨.bin .cmp .q (.reg .r8) (.mem { base := some .r12, disp := 56 }), 5⟩
  | 0x0f :: 0x83 :: 0x6e :: 0xff :: 0xff :: 0xff :: _ => some ⟨.jcc .ae (-146), 6⟩
  | 0x4d :: 0x89 :: 0x44 :: 0x24 :: 0x38 :: _ => some ⟨.mov .q (.mem { base := some .r12, disp := 56 }) (.reg .r8), 5⟩
  | 0xe9 :: 0x64 :: 0xff :: 0xff :: 0xff :: _ => some ⟨.jmp (.rel (-156)), 5⟩
  | 0x48 :: 0xc1 :: 0xe9 :: 0x18 :: _ => some ⟨.shift .shr .q (.reg .rcx) (.imm8 24), 4⟩
  | 0xf6 :: 0xc1 :: 0x04 :: _ => some ⟨.bin .test .b (.reg .rcx) (.imm 4), 3⟩
  | 0x74 :: 0x0c :: _ => some ⟨.jcc .e 12, 2⟩
  | 0x4c :: 0x3b :: 0x44 :: 0x24 :: 0x18 :: _ => some ⟨.bin .cmp .q (.reg .r8) (.mem { base := some .rsp, disp := 24 }), 5⟩
  | 0x76 :: 0x05 :: _ => some ⟨.jcc .be 5, 2⟩
  | 0x4c :: 0x89 :: 0x44 :: 0x24 :: 0x18 :: _ => some ⟨.mov .q (.mem { base := some .rsp, disp := 24 }) (.reg .r8), 5⟩
  | 0xf6 :: 0xc1 :: 0x02 :: _ => some ⟨.bin .test .b (.reg .rcx) (.imm 2), 3⟩
  | 0x74 :: 0x75 :: _ => some ⟨.jcc .e 117, 2⟩
  | 0x4c :: 0x3b :: 0x83 :: 0xf0 :: 0x08 :: 0x00 :: 0x00 :: _ => some ⟨.bin .cmp .q (.reg .r8) (.mem { base := some .rbx, disp := 2288 }), 7⟩
  | 0x76 :: 0x6c :: _ => some ⟨.jcc .be 108, 2⟩
  | 0x4c :: 0x8b :: 0x4c :: 0x24 :: 0x40 :: _ => some ⟨.mov .q (.reg .r9) (.mem { base := some .rsp, disp := 64 }), 5⟩
  | 0x4c :: 0x8b :: 0x54 :: 0x24 :: 0x48 :: _ => some ⟨.mov .q (.reg .r10) (.mem { base := some .rsp, disp := 72 }), 5⟩
  | 0x31 :: 0xd2 :: _ => some ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
  | 0x4d :: 0x85 :: 0xd2 :: _ => some ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩
  | 0x74 :: 0x1c :: _ => some ⟨.jcc .e 28, 2⟩
  | 0x4d :: 0x8b :: 0x59 :: 0x08 :: _ => some ⟨.mov .q (.reg .r11) (.mem { base := some .r9, disp := 8 }), 4⟩
  | 0x4d :: 0x39 :: 0xc3 :: _ => some ⟨.bin .cmp .q (.reg .r11) (.reg .r8), 3⟩
  | 0x73 :: 0x13 :: _ => some ⟨.jcc .ae 19, 2⟩
  | 0x41 :: 0xf6 :: 0x41 :: 0x10 :: 0x04 :: _ => some ⟨.bin .test .b (.mem { base := some .r9, disp := 16 }) (.imm 4), 5⟩
  | 0x74 :: 0x03 :: _ => some ⟨.jcc .e 3, 2⟩
  | 0x4c :: 0x89 :: 0xda :: _ => some ⟨.mov .q (.reg .rdx) (.reg .r11), 3⟩
  | 0x49 :: 0x83 :: 0xc1 :: 0x18 :: _ => some ⟨.bin .add .q (.reg .r9) (.imm 24), 4⟩
  | 0x49 :: 0xff :: 0xca :: _ => some ⟨.un .dec .q (.reg .r10), 3⟩
  | 0xeb :: 0xdf :: _ => some ⟨.jmp (.rel (-33)), 2⟩
  | 0x4c :: 0x89 :: 0x4c :: 0x24 :: 0x40 :: _ => some ⟨.mov .q (.mem { base := some .rsp, disp := 64 }) (.reg .r9), 5⟩
  | 0x4c :: 0x89 :: 0x54 :: 0x24 :: 0x48 :: _ => some ⟨.mov .q (.mem { base := some .rsp, disp := 72 }) (.reg .r10), 5⟩
  | 0x4c :: 0x8b :: 0x4c :: 0x24 :: 0x50 :: _ => some ⟨.mov .q (.reg .r9) (.mem { base := some .rsp, disp := 80 }), 5⟩
  | 0x4d :: 0x85 :: 0xc9 :: _ => some ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩
  | 0x74 :: 0x0f :: _ => some ⟨.jcc .e 15, 2⟩
  | 0x48 :: 0x85 :: 0xd2 :: _ => some ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩
  | 0x74 :: 0x0d :: _ => some ⟨.jcc .e 13, 2⟩
  | 0x4c :: 0x8b :: 0x4c :: 0x24 :: 0x58 :: _ => some ⟨.mov .q (.reg .r9) (.mem { base := some .rsp, disp := 88 }), 5⟩
  | 0x49 :: 0x39 :: 0xd1 :: _ => some ⟨.bin .cmp .q (.reg .r9) (.reg .rdx), 3⟩
  | 0x4d :: 0x89 :: 0xc1 :: _ => some ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩
  | 0x4c :: 0x89 :: 0x4c :: 0x24 :: 0x50 :: _ => some ⟨.mov .q (.mem { base := some .rsp, disp := 80 }) (.reg .r9), 5⟩
  | 0x4c :: 0x89 :: 0x44 :: 0x24 :: 0x58 :: _ => some ⟨.mov .q (.mem { base := some .rsp, disp := 88 }) (.reg .r8), 5⟩
  | 0x4d :: 0x29 :: 0xc8 :: _ => some ⟨.bin .sub .q (.reg .r8) (.reg .r9), 3⟩
  | 0x4c :: 0x3b :: 0x44 :: 0x24 :: 0x60 :: _ => some ⟨.bin .cmp .q (.reg .r8) (.mem { base := some .rsp, disp := 96 }), 5⟩
  | 0x4c :: 0x89 :: 0x44 :: 0x24 :: 0x60 :: _ => some ⟨.mov .q (.mem { base := some .rsp, disp := 96 }) (.reg .r8), 5⟩
  | 0x48 :: 0x89 :: 0xc7 :: _ => some ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩
  | 0x31 :: 0xf6 :: _ => some ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩
  | 0xe8 :: 0x38 :: 0xf6 :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-2504)), 5⟩
  | 0xe9 :: 0xc6 :: 0xfe :: 0xff :: 0xff :: _ => some ⟨.jmp (.rel (-314)), 5⟩
  | 0x48 :: 0x83 :: 0x7c :: 0x24 :: 0x18 :: 0x00 :: _ => some ⟨.bin .cmp .q (.mem { base := some .rsp, disp := 24 }) (.imm 0), 6⟩
  | 0x74 :: 0x14 :: _ => some ⟨.jcc .e 20, 2⟩
  | 0x48 :: 0x8d :: 0x74 :: 0x24 :: 0x18 :: _ => some ⟨.lea .q .rsi { base := some .rsp, disp := 24 }, 5⟩
  | 0x49 :: 0x8d :: 0x97 :: 0xd0 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.lea .q .rdx { base := some .r15, disp := 208 }, 7⟩
  | 0xe8 :: 0xa7 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.call (.rel 167), 5⟩
  | 0x48 :: 0x83 :: 0x7c :: 0x24 :: 0x60 :: 0x00 :: _ => some ⟨.bin .cmp .q (.mem { base := some .rsp, disp := 96 }) (.imm 0), 6⟩
  | 0x48 :: 0x8d :: 0x74 :: 0x24 :: 0x60 :: _ => some ⟨.lea .q .rsi { base := some .rsp, disp := 96 }, 5⟩
  | 0xe8 :: 0x12 :: 0x05 :: 0x00 :: 0x00 :: _ => some ⟨.call (.rel 1298), 5⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xeb :: 0x05 :: _ => some ⟨.jmp (.rel 5), 2⟩
  | 0xb8 :: 0x02 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 2), 5⟩
  | 0x48 :: 0x83 :: 0xc4 :: 0x78 :: _ => some ⟨.bin .add .q (.reg .rsp) (.imm 120), 4⟩
  | 0x41 :: 0x5f :: _ => some ⟨.pop .q (.reg .r15), 2⟩
  | 0x41 :: 0x5e :: _ => some ⟨.pop .q (.reg .r14), 2⟩
  | 0x41 :: 0x5d :: _ => some ⟨.pop .q (.reg .r13), 2⟩
  | 0x41 :: 0x5c :: _ => some ⟨.pop .q (.reg .r12), 2⟩
  | 0x5d :: _ => some ⟨.pop .q (.reg .rbp), 1⟩
  | 0x5b :: _ => some ⟨.pop .q (.reg .rbx), 1⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def memoryImage (base : Word) (memory : Mem) : List UInt8 :=
  (List.range Artifact.x86Image.length).map
    fun i => UInt8.ofBitVec (memory.read (base + BitVec.ofNat 64 i))

def fetch (base : Word) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop (s.rip - base).toNat)

def observe (s : Cpu) (i : Instr) : List MachineEvent :=
  let next := s.rip + BitVec.ofNat 64 i.len
  .fetch s.rip i.len :: match i.op with
    | .push .q (.reg _) | .call (.rel _) => [.write (s.regs.rsp - 8) 8]
    | .pop .q (.reg _) | .ret => [.read s.regs.rsp 8]
    | .mov size _ (.mem a) | .bin _ size _ (.mem a) => [.read (a.addr s next) size.bytes]
    | .mov size (.mem a) _ => [.write (a.addr s next) size.bytes]
    | .bin .cmp size (.mem a) _ | .bin .test size (.mem a) _ =>
      [.read (a.addr s next) size.bytes]
    | .un _ size (.mem a) => [.read (a.addr s next) size.bytes, .write (a.addr s next) size.bytes]
    | _ => []

inductive Fetched (base : Word) : Cpu → List MachineEvent → Cpu → Prop where
  | done (s : Cpu) : Fetched base s [] s
  | next {s t : Cpu} {i : Instr} {tail : List MachineEvent}
      (running : s.ms = none)
      (instruction : fetch base s = some i)
      (rest : Fetched base (step i s) tail t) :
      Fetched base s (observe s i ++ tail) t

end Quic.DetectLoss.X86_64
