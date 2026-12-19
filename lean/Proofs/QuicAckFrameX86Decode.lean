import Expected.QuicAckFrameX86Program
namespace Quic.AckFrame.X86_64
open X86

theorem decode_53 :
    decode [0x53] = some ⟨.push .q (.reg .rbx), 1⟩ := rfl

theorem decode_55 :
    decode [0x55] = some ⟨.push .q (.reg .rbp), 1⟩ := rfl

theorem decode_4154 :
    decode [0x41,0x54] = some ⟨.push .q (.reg .r12), 2⟩ := rfl

theorem decode_4155 :
    decode [0x41,0x55] = some ⟨.push .q (.reg .r13), 2⟩ := rfl

theorem decode_4883ec38 :
    decode [0x48,0x83,0xec,0x38] = some ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩ := rfl

theorem decode_4989d4 :
    decode [0x49,0x89,0xd4] = some ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩ := rfl

theorem decode_4889f5 :
    decode [0x48,0x89,0xf5] = some ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ := rfl

theorem decode_488d5f50 :
    decode [0x48,0x8d,0x5f,0x50] = some ⟨.lea .q .rbx {base := some .rdi, disp := 80}, 4⟩ := rfl

theorem decode_4989cd :
    decode [0x49,0x89,0xcd] = some ⟨.mov .q (.reg .r13) (.reg .rcx), 3⟩ := rfl

theorem decode_488b0e :
    decode [0x48,0x8b,0x0e] = some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩ := rfl

theorem decode_b8a0040000 :
    decode [0xb8,0xa0,0x04,0x00,0x00] = some ⟨.mov .d (.reg .rax) (.imm 1184), 5⟩ := rfl

theorem decode_4829c8 :
    decode [0x48,0x29,0xc8] = some ⟨.bin .sub .q (.reg .rax) (.reg .rcx), 3⟩ := rfl

theorem decode_4883f828 :
    decode [0x48,0x83,0xf8,0x28] = some ⟨.bin .cmp .q (.reg .rax) (.imm 40), 4⟩ := rfl

theorem decode_0f8235020000 :
    decode [0x0f,0x82,0x35,0x02,0x00,0x00] = some ⟨.jcc .b 565, 6⟩ := rfl

theorem decode_4c8b4748 :
    decode [0x4c,0x8b,0x47,0x48] = some ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 72}), 4⟩ := rfl

theorem decode_49ffc8 :
    decode [0x49,0xff,0xc8] = some ⟨.un .dec .q (.reg .r8), 3⟩ := rfl

theorem decode_4883e820 :
    decode [0x48,0x83,0xe8,0x20] = some ⟨.bin .sub .q (.reg .rax) (.imm 32), 4⟩ := rfl

theorem decode_48c1e804 :
    decode [0x48,0xc1,0xe8,0x04] = some ⟨.shift .shr .q (.reg .rax) (.imm8 4), 4⟩ := rfl

theorem decode_4c39c0 :
    decode [0x4c,0x39,0xc0] = some ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩ := rfl

theorem decode_7303 :
    decode [0x73,0x03] = some ⟨.jcc .ae 3, 2⟩ := rfl

theorem decode_4989c0 :
    decode [0x49,0x89,0xc0] = some ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩ := rfl

theorem decode_4c89442408 :
    decode [0x4c,0x89,0x44,0x24,0x08] = some ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .r8), 5⟩ := rfl

theorem decode_498d3c0c :
    decode [0x49,0x8d,0x3c,0x0c] = some ⟨.lea .q .rdi {base := some .r12, index := some .rcx}, 4⟩ := rfl

theorem decode_c60702 :
    decode [0xc6,0x07,0x02] = some ⟨.mov .b (.mem {base := some .rdi}) (.imm 2), 3⟩ := rfl

theorem decode_48ffc7 :
    decode [0x48,0xff,0xc7] = some ⟨.un .inc .q (.reg .rdi), 3⟩ := rfl

theorem decode_488b7308 :
    decode [0x48,0x8b,0x73,0x08] = some ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx, disp := 8}), 4⟩ := rfl

theorem decode_4889742410 :
    decode [0x48,0x89,0x74,0x24,0x10] = some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rsi), 5⟩ := rfl

theorem decode_48c744241808000000 :
    decode [0x48,0xc7,0x44,0x24,0x18,0x08,0x00,0x00,0x00] = some ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.imm 8), 9⟩ := rfl

theorem decode_48897c2430 :
    decode [0x48,0x89,0x7c,0x24,0x30] = some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩ := rfl

theorem decode_488d7c2410 :
    decode [0x48,0x8d,0x7c,0x24,0x10] = some ⟨.lea .q .rdi {base := some .rsp, disp := 16}, 5⟩ := rfl

theorem decode_488d742418 :
    decode [0x48,0x8d,0x74,0x24,0x18] = some ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩ := rfl

theorem decode_488d542420 :
    decode [0x48,0x8d,0x54,0x24,0x20] = some ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ := rfl

theorem decode_e833fffeff :
    decode [0xe8,0x33,0xff,0xfe,0xff] = some ⟨.call (.rel (-65741)), 5⟩ := rfl

theorem decode_85c0 :
    decode [0x85,0xc0] = some ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ := rfl

theorem decode_7402 :
    decode [0x74,0x02] = some ⟨.jcc .e 2, 2⟩ := rfl

theorem decode_0f0b :
    decode [0x0f,0x0b] = some ⟨.ud2, 2⟩ := rfl

theorem decode_488b7c2430 :
    decode [0x48,0x8b,0x7c,0x24,0x30] = some ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 48}), 5⟩ := rfl

theorem decode_488d742428 :
    decode [0x48,0x8d,0x74,0x24,0x28] = some ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩ := rfl

theorem decode_488b542420 :
    decode [0x48,0x8b,0x54,0x24,0x20] = some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 5⟩ := rfl

theorem decode_4889d1 :
    decode [0x48,0x89,0xd1] = some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ := rfl

theorem decode_f3a4 :
    decode [0xf3,0xa4] = some ⟨.repstrop .rep .movs .b, 2⟩ := rfl

theorem decode_4889f8 :
    decode [0x48,0x89,0xf8] = some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ := rfl

theorem decode_31f6 :
    decode [0x31,0xf6] = some ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩ := rfl

theorem decode_48837d1002 :
    decode [0x48,0x83,0x7d,0x10,0x02] = some ⟨.bin .cmp .q (.mem {base := some .rbp, disp := 16}) (.imm 2), 5⟩ := rfl

theorem decode_751e :
    decode [0x75,0x1e] = some ⟨.jcc .ne 30, 2⟩ := rfl

theorem decode_488b7508 :
    decode [0x48,0x8b,0x75,0x08] = some ⟨.mov .q (.reg .rsi) (.mem {base := some .rbp, disp := 8}), 4⟩ := rfl

theorem decode_482b73d0 :
    decode [0x48,0x2b,0x73,0xd0] = some ⟨.bin .sub .q (.reg .rsi) (.mem {base := some .rbx, disp := (-48)}), 4⟩ := rfl

theorem decode_7302 :
    decode [0x73,0x02] = some ⟨.jcc .ae 2, 2⟩ := rfl

theorem decode_48c1ee03 :
    decode [0x48,0xc1,0xee,0x03] = some ⟨.shift .shr .q (.reg .rsi) (.imm8 3), 4⟩ := rfl

theorem decode_4881feffffff3f :
    decode [0x48,0x81,0xfe,0xff,0xff,0xff,0x3f] = some ⟨.bin .cmp .q (.reg .rsi) (.imm 1073741823), 7⟩ := rfl

theorem decode_7605 :
    decode [0x76,0x05] = some ⟨.jcc .be 5, 2⟩ := rfl

theorem decode_beffffff3f :
    decode [0xbe,0xff,0xff,0xff,0x3f] = some ⟨.mov .d (.reg .rsi) (.imm 1073741823), 5⟩ := rfl

theorem decode_4889c7 :
    decode [0x48,0x89,0xc7] = some ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩ := rfl

theorem decode_e8c5fefeff :
    decode [0xe8,0xc5,0xfe,0xfe,0xff] = some ⟨.call (.rel (-65851)), 5⟩ := rfl

theorem decode_488b742408 :
    decode [0x48,0x8b,0x74,0x24,0x08] = some ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩ := rfl

theorem decode_e879fefeff :
    decode [0xe8,0x79,0xfe,0xfe,0xff] = some ⟨.call (.rel (-65927)), 5⟩ := rfl

theorem decode_482b33 :
    decode [0x48,0x2b,0x33] = some ⟨.bin .sub .q (.reg .rsi) (.mem {base := some .rbx}), 3⟩ := rfl

theorem decode_e82bfefeff :
    decode [0xe8,0x2b,0xfe,0xfe,0xff] = some ⟨.call (.rel (-66005)), 5⟩ := rfl

theorem decode_48837c240800 :
    decode [0x48,0x83,0x7c,0x24,0x08,0x00] = some ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 8}) (.imm 0), 6⟩ := rfl

theorem decode_0f84ae000000 :
    decode [0x0f,0x84,0xae,0x00,0x00,0x00] = some ⟨.jcc .e 174, 6⟩ := rfl

theorem decode_488b33 :
    decode [0x48,0x8b,0x33] = some ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx}), 3⟩ := rfl

theorem decode_4883c310 :
    decode [0x48,0x83,0xc3,0x10] = some ⟨.bin .add .q (.reg .rbx) (.imm 16), 4⟩ := rfl

theorem decode_482b7308 :
    decode [0x48,0x2b,0x73,0x08] = some ⟨.bin .sub .q (.reg .rsi) (.mem {base := some .rbx, disp := 8}), 4⟩ := rfl

theorem decode_4883ee02 :
    decode [0x48,0x83,0xee,0x02] = some ⟨.bin .sub .q (.reg .rsi) (.imm 2), 4⟩ := rfl

theorem decode_e8c9fdfeff :
    decode [0xe8,0xc9,0xfd,0xfe,0xff] = some ⟨.call (.rel (-66103)), 5⟩ := rfl

theorem decode_e87bfdfeff :
    decode [0xe8,0x7b,0xfd,0xfe,0xff] = some ⟨.call (.rel (-66181)), 5⟩ := rfl

theorem decode_48ff4c2408 :
    decode [0x48,0xff,0x4c,0x24,0x08] = some ⟨.un .dec .q (.mem {base := some .rsp, disp := 8}), 5⟩ := rfl

theorem decode_e946ffffff :
    decode [0xe9,0x46,0xff,0xff,0xff] = some ⟨.jmp (.rel (-186)), 5⟩ := rfl

theorem decode_4c29e0 :
    decode [0x4c,0x29,0xe0] = some ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩ := rfl

theorem decode_eb02 :
    decode [0xeb,0x02] = some ⟨.jmp (.rel 2), 2⟩ := rfl

theorem decode_31c0 :
    decode [0x31,0xc0] = some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl

theorem decode_49894500 :
    decode [0x49,0x89,0x45,0x00] = some ⟨.mov .q (.mem {base := some .r13}) (.reg .rax), 4⟩ := rfl

theorem decode_4883c438 :
    decode [0x48,0x83,0xc4,0x38] = some ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩ := rfl

theorem decode_415d :
    decode [0x41,0x5d] = some ⟨.pop .q (.reg .r13), 2⟩ := rfl

theorem decode_415c :
    decode [0x41,0x5c] = some ⟨.pop .q (.reg .r12), 2⟩ := rfl

theorem decode_5d :
    decode [0x5d] = some ⟨.pop .q (.reg .rbp), 1⟩ := rfl

theorem decode_5b :
    decode [0x5b] = some ⟨.pop .q (.reg .rbx), 1⟩ := rfl

theorem decode_c3 :
    decode [0xc3] = some ⟨.ret, 1⟩ := rfl

end Quic.AckFrame.X86_64
