import Expected.QuicCertExtsX86Program
namespace Quic.CertExts.X86_64
open X86

theorem decode_53 :
    decode [0x53] = some ⟨.push .q (.reg .rbx), 1⟩ := rfl

theorem decode_55 :
    decode [0x55] = some ⟨.push .q (.reg .rbp), 1⟩ := rfl

theorem decode_4154 :
    decode [0x41,0x54] = some ⟨.push .q (.reg .r12), 2⟩ := rfl

theorem decode_4155 :
    decode [0x41,0x55] = some ⟨.push .q (.reg .r13), 2⟩ := rfl

theorem decode_4156 :
    decode [0x41,0x56] = some ⟨.push .q (.reg .r14), 2⟩ := rfl

theorem decode_4157 :
    decode [0x41,0x57] = some ⟨.push .q (.reg .r15), 2⟩ := rfl

theorem decode_4881ec18050000 :
    decode [0x48,0x81,0xec,0x18,0x05,0x00,0x00] = some ⟨.bin .sub .q (.reg .rsp) (.imm 1304), 7⟩ := rfl

theorem decode_4889fb :
    decode [0x48,0x89,0xfb] = some ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ := rfl

theorem decode_4989d6 :
    decode [0x49,0x89,0xd6] = some ⟨.mov .q (.reg .r14) (.reg .rdx), 3⟩ := rfl

theorem decode_4c8b26 :
    decode [0x4c,0x8b,0x26] = some ⟨.mov .q (.reg .r12) (.mem {base := some .rsi}), 3⟩ := rfl

theorem decode_488b6e08 :
    decode [0x48,0x8b,0x6e,0x08] = some ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi, disp := 8}), 4⟩ := rfl

theorem decode_48896c2448 :
    decode [0x48,0x89,0x6c,0x24,0x48] = some ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rbp), 5⟩ := rfl

theorem decode_48c744245000000000 :
    decode [0x48,0xc7,0x44,0x24,0x50,0x00,0x00,0x00,0x00] = some ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.imm 0), 9⟩ := rfl

theorem decode_48c744245800000000 :
    decode [0x48,0xc7,0x44,0x24,0x58,0x00,0x00,0x00,0x00] = some ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.imm 0), 9⟩ := rfl

theorem decode_4901ec :
    decode [0x49,0x01,0xec] = some ⟨.bin .add .q (.reg .r12) (.reg .rbp), 3⟩ := rfl

theorem decode_4c8dbc2480000000 :
    decode [0x4c,0x8d,0xbc,0x24,0x80,0x00,0x00,0x00] = some ⟨.lea .q .r15 {base := some .rsp, disp := 128}, 8⟩ := rfl

theorem decode_4c89e0 :
    decode [0x4c,0x89,0xe0] = some ⟨.mov .q (.reg .rax) (.reg .r12), 3⟩ := rfl

theorem decode_4829e8 :
    decode [0x48,0x29,0xe8] = some ⟨.bin .sub .q (.reg .rax) (.reg .rbp), 3⟩ := rfl

theorem decode_4889442420 :
    decode [0x48,0x89,0x44,0x24,0x20] = some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ := rfl

theorem decode_48896c2428 :
    decode [0x48,0x89,0x6c,0x24,0x28] = some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rbp), 5⟩ := rfl

theorem decode_4889df :
    decode [0x48,0x89,0xdf] = some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ := rfl

theorem decode_488d742420 :
    decode [0x48,0x8d,0x74,0x24,0x20] = some ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ := rfl

theorem decode_488d542430 :
    decode [0x48,0x8d,0x54,0x24,0x30] = some ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ := rfl

theorem decode_e89ef3ffff :
    decode [0xe8,0x9e,0xf3,0xff,0xff] = some ⟨.call (.rel (-3170)), 5⟩ := rfl

theorem decode_4885c0 :
    decode [0x48,0x85,0xc0] = some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ := rfl

theorem decode_0f85f5020000 :
    decode [0x0f,0x85,0xf5,0x02,0x00,0x00] = some ⟨.jcc .ne 757, 6⟩ := rfl

theorem decode_488b4c2430 :
    decode [0x48,0x8b,0x4c,0x24,0x30] = some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 48}), 5⟩ := rfl

theorem decode_4c8b442438 :
    decode [0x4c,0x8b,0x44,0x24,0x38] = some ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 56}), 5⟩ := rfl

theorem decode_4c8b4c2440 :
    decode [0x4c,0x8b,0x4c,0x24,0x40] = some ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 64}), 5⟩ := rfl

theorem decode_4901e8 :
    decode [0x49,0x01,0xe8] = some ⟨.bin .add .q (.reg .r8) (.reg .rbp), 3⟩ := rfl

theorem decode_4901e9 :
    decode [0x49,0x01,0xe9] = some ⟨.bin .add .q (.reg .r9) (.reg .rbp), 3⟩ := rfl

theorem decode_4883f930 :
    decode [0x48,0x83,0xf9,0x30] = some ⟨.bin .cmp .q (.reg .rcx) (.imm 48), 4⟩ := rfl

theorem decode_0f85d6020000 :
    decode [0x0f,0x85,0xd6,0x02,0x00,0x00] = some ⟨.jcc .ne 726, 6⟩ := rfl

theorem decode_4d39e1 :
    decode [0x4d,0x39,0xe1] = some ⟨.bin .cmp .q (.reg .r9) (.reg .r12), 3⟩ := rfl

theorem decode_0f85cd020000 :
    decode [0x0f,0x85,0xcd,0x02,0x00,0x00] = some ⟨.jcc .ne 717, 6⟩ := rfl

theorem decode_4c89c5 :
    decode [0x4c,0x89,0xc5] = some ⟨.mov .q (.reg .rbp) (.reg .r8), 3⟩ := rfl

theorem decode_4c39e5 :
    decode [0x4c,0x39,0xe5] = some ⟨.bin .cmp .q (.reg .rbp) (.reg .r12), 3⟩ := rfl

theorem decode_0f84ab020000 :
    decode [0x0f,0x84,0xab,0x02,0x00,0x00] = some ⟨.jcc .e 683, 6⟩ := rfl

theorem decode_e83ff3ffff :
    decode [0xe8,0x3f,0xf3,0xff,0xff] = some ⟨.call (.rel (-3265)), 5⟩ := rfl

theorem decode_0f8596020000 :
    decode [0x0f,0x85,0x96,0x02,0x00,0x00] = some ⟨.jcc .ne 662, 6⟩ := rfl

theorem decode_0f8577020000 :
    decode [0x0f,0x85,0x77,0x02,0x00,0x00] = some ⟨.jcc .ne 631, 6⟩ := rfl

theorem decode_4d89cd :
    decode [0x4d,0x89,0xcd] = some ⟨.mov .q (.reg .r13) (.reg .r9), 3⟩ := rfl

theorem decode_4c89e8 :
    decode [0x4c,0x89,0xe8] = some ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩ := rfl

theorem decode_e8eff2ffff :
    decode [0xe8,0xef,0xf2,0xff,0xff] = some ⟨.call (.rel (-3345)), 5⟩ := rfl

theorem decode_0f8546020000 :
    decode [0x0f,0x85,0x46,0x02,0x00,0x00] = some ⟨.jcc .ne 582, 6⟩ := rfl

theorem decode_4883f906 :
    decode [0x48,0x83,0xf9,0x06] = some ⟨.bin .cmp .q (.reg .rcx) (.imm 6), 4⟩ := rfl

theorem decode_0f8527020000 :
    decode [0x0f,0x85,0x27,0x02,0x00,0x00] = some ⟨.jcc .ne 551, 6⟩ := rfl

theorem decode_4c890424 :
    decode [0x4c,0x89,0x04,0x24] = some ⟨.mov .q (.mem {base := some .rsp}) (.reg .r8), 4⟩ := rfl

theorem decode_4c89cd :
    decode [0x4c,0x89,0xcd] = some ⟨.mov .q (.reg .rbp) (.reg .r9), 3⟩ := rfl

theorem decode_4d29c1 :
    decode [0x4d,0x29,0xc1] = some ⟨.bin .sub .q (.reg .r9) (.reg .r8), 3⟩ := rfl

theorem decode_0f8417020000 :
    decode [0x0f,0x84,0x17,0x02,0x00,0x00] = some ⟨.jcc .e 535, 6⟩ := rfl

theorem decode_4c894c2408 :
    decode [0x4c,0x89,0x4c,0x24,0x08] = some ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .r9), 5⟩ := rfl

theorem decode_4c89c0 :
    decode [0x4c,0x89,0xc0] = some ⟨.mov .q (.reg .rax) (.reg .r8), 3⟩ := rfl

theorem decode_31c9 :
    decode [0x31,0xc9] = some ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ := rfl

theorem decode_31d2 :
    decode [0x31,0xd2] = some ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ := rfl

theorem decode_4c0fb61403 :
    decode [0x4c,0x0f,0xb6,0x14,0x03] = some ⟨.movx .zero .q .b .r10 (.mem {base := some .rbx, index := some .rax}), 5⟩ := rfl

theorem decode_f7c180000000 :
    decode [0xf7,0xc1,0x80,0x00,0x00,0x00] = some ⟨.bin .test .d (.reg .rcx) (.imm 128), 6⟩ := rfl

theorem decode_750d :
    decode [0x75,0x0d] = some ⟨.jcc .ne 13, 2⟩ := rfl

theorem decode_4981fa80000000 :
    decode [0x49,0x81,0xfa,0x80,0x00,0x00,0x00] = some ⟨.bin .cmp .q (.reg .r10) (.imm 128), 7⟩ := rfl

theorem decode_0f84f1010000 :
    decode [0x0f,0x84,0xf1,0x01,0x00,0x00] = some ⟨.jcc .e 497, 6⟩ := rfl

theorem decode_48c1e208 :
    decode [0x48,0xc1,0xe2,0x08] = some ⟨.shift .shl .q (.reg .rdx) (.imm8 8), 4⟩ := rfl

theorem decode_4c09d2 :
    decode [0x4c,0x09,0xd2] = some ⟨.bin .or .q (.reg .rdx) (.reg .r10), 3⟩ := rfl

theorem decode_4c89d1 :
    decode [0x4c,0x89,0xd1] = some ⟨.mov .q (.reg .rcx) (.reg .r10), 3⟩ := rfl

theorem decode_48ffc0 :
    decode [0x48,0xff,0xc0] = some ⟨.un .inc .q (.reg .rax), 3⟩ := rfl

theorem decode_4839e8 :
    decode [0x48,0x39,0xe8] = some ⟨.bin .cmp .q (.reg .rax) (.reg .rbp), 3⟩ := rfl

theorem decode_72d4 :
    decode [0x72,0xd4] = some ⟨.jcc .b (-44), 2⟩ := rfl

theorem decode_0f85d3010000 :
    decode [0x0f,0x85,0xd3,0x01,0x00,0x00] = some ⟨.jcc .ne 467, 6⟩ := rfl

theorem decode_4889542418 :
    decode [0x48,0x89,0x54,0x24,0x18] = some ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rdx), 5⟩ := rfl

theorem decode_488d842480000000 :
    decode [0x48,0x8d,0x84,0x24,0x80,0x00,0x00,0x00] = some ⟨.lea .q .rax {base := some .rsp, disp := 128}, 8⟩ := rfl

theorem decode_4c39f8 :
    decode [0x4c,0x39,0xf8] = some ⟨.bin .cmp .q (.reg .rax) (.reg .r15), 3⟩ := rfl

theorem decode_7437 :
    decode [0x74,0x37] = some ⟨.jcc .e 55, 2⟩ := rfl

theorem decode_480fb708 :
    decode [0x48,0x0f,0xb7,0x08] = some ⟨.movx .zero .q .w .rcx (.mem {base := some .rax}), 4⟩ := rfl

theorem decode_480fb75002 :
    decode [0x48,0x0f,0xb7,0x50,0x02] = some ⟨.movx .zero .q .w .rdx (.mem {base := some .rax, disp := 2}), 5⟩ := rfl

theorem decode_4883c004 :
    decode [0x48,0x83,0xc0,0x04] = some ⟨.bin .add .q (.reg .rax) (.imm 4), 4⟩ := rfl

theorem decode_4c39ca :
    decode [0x4c,0x39,0xca] = some ⟨.bin .cmp .q (.reg .rdx) (.reg .r9), 3⟩ := rfl

theorem decode_75e9 :
    decode [0x75,0xe9] = some ⟨.jcc .ne (-23), 2⟩ := rfl

theorem decode_4801d9 :
    decode [0x48,0x01,0xd9] = some ⟨.bin .add .q (.reg .rcx) (.reg .rbx), 3⟩ := rfl

theorem decode_4a8d1403 :
    decode [0x4a,0x8d,0x14,0x03] = some ⟨.lea .q .rdx {base := some .rbx, index := some .r8}, 4⟩ := rfl

theorem decode_31f6 :
    decode [0x31,0xf6] = some ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩ := rfl

theorem decode_4c0fb61431 :
    decode [0x4c,0x0f,0xb6,0x14,0x31] = some ⟨.movx .zero .q .b .r10 (.mem {base := some .rcx, index := some .rsi}), 5⟩ := rfl

theorem decode_4c0fb61c32 :
    decode [0x4c,0x0f,0xb6,0x1c,0x32] = some ⟨.movx .zero .q .b .r11 (.mem {base := some .rdx, index := some .rsi}), 5⟩ := rfl

theorem decode_4d39d3 :
    decode [0x4d,0x39,0xd3] = some ⟨.bin .cmp .q (.reg .r11) (.reg .r10), 3⟩ := rfl

theorem decode_75d1 :
    decode [0x75,0xd1] = some ⟨.jcc .ne (-47), 2⟩ := rfl

theorem decode_48ffc6 :
    decode [0x48,0xff,0xc6] = some ⟨.un .inc .q (.reg .rsi), 3⟩ := rfl

theorem decode_4c39ce :
    decode [0x4c,0x39,0xce] = some ⟨.bin .cmp .q (.reg .rsi) (.reg .r9), 3⟩ := rfl

theorem decode_72e9 :
    decode [0x72,0xe9] = some ⟨.jcc .b (-23), 2⟩ := rfl

theorem decode_e98a010000 :
    decode [0xe9,0x8a,0x01,0x00,0x00] = some ⟨.jmp (.rel 394), 5⟩ := rfl

theorem decode_48c744241000000000 :
    decode [0x48,0xc7,0x44,0x24,0x10,0x00,0x00,0x00,0x00] = some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 0), 9⟩ := rfl

theorem decode_e8fff1ffff :
    decode [0xe8,0xff,0xf1,0xff,0xff] = some ⟨.call (.rel (-3585)), 5⟩ := rfl

theorem decode_0f8556010000 :
    decode [0x0f,0x85,0x56,0x01,0x00,0x00] = some ⟨.jcc .ne 342, 6⟩ := rfl

theorem decode_4883f901 :
    decode [0x48,0x83,0xf9,0x01] = some ⟨.bin .cmp .q (.reg .rcx) (.imm 1), 4⟩ := rfl

theorem decode_7567 :
    decode [0x75,0x67] = some ⟨.jcc .ne 103, 2⟩ := rfl

theorem decode_4c89c8 :
    decode [0x4c,0x89,0xc8] = some ⟨.mov .q (.reg .rax) (.reg .r9), 3⟩ := rfl

theorem decode_4c29c0 :
    decode [0x4c,0x29,0xc0] = some ⟨.bin .sub .q (.reg .rax) (.reg .r8), 3⟩ := rfl

theorem decode_4883f801 :
    decode [0x48,0x83,0xf8,0x01] = some ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩ := rfl

theorem decode_0f852b010000 :
    decode [0x0f,0x85,0x2b,0x01,0x00,0x00] = some ⟨.jcc .ne 299, 6⟩ := rfl

theorem decode_42803c03ff :
    decode [0x42,0x80,0x3c,0x03,0xff] = some ⟨.bin .cmp .b (.mem {base := some .rbx, index := some .r8}) (.imm (-1)), 5⟩ := rfl

theorem decode_0f8520010000 :
    decode [0x0f,0x85,0x20,0x01,0x00,0x00] = some ⟨.jcc .ne 288, 6⟩ := rfl

theorem decode_48c744241001000000 :
    decode [0x48,0xc7,0x44,0x24,0x10,0x01,0x00,0x00,0x00] = some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 1), 9⟩ := rfl

theorem decode_e892f1ffff :
    decode [0xe8,0x92,0xf1,0xff,0xff] = some ⟨.call (.rel (-3694)), 5⟩ := rfl

theorem decode_0f85e9000000 :
    decode [0x0f,0x85,0xe9,0x00,0x00,0x00] = some ⟨.jcc .ne 233, 6⟩ := rfl

theorem decode_4883f904 :
    decode [0x48,0x83,0xf9,0x04] = some ⟨.bin .cmp .q (.reg .rcx) (.imm 4), 4⟩ := rfl

theorem decode_0f85ca000000 :
    decode [0x0f,0x85,0xca,0x00,0x00,0x00] = some ⟨.jcc .ne 202, 6⟩ := rfl

theorem decode_4d39e9 :
    decode [0x4d,0x39,0xe9] = some ⟨.bin .cmp .q (.reg .r9) (.reg .r13), 3⟩ := rfl

theorem decode_0f85c1000000 :
    decode [0x0f,0x85,0xc1,0x00,0x00,0x00] = some ⟨.jcc .ne 193, 6⟩ := rfl

theorem decode_4c8b1424 :
    decode [0x4c,0x8b,0x14,0x24] = some ⟨.mov .q (.reg .r10) (.mem {base := some .rsp}), 4⟩ := rfl

theorem decode_4c8b5c2408 :
    decode [0x4c,0x8b,0x5c,0x24,0x08] = some ⟨.mov .q (.reg .r11) (.mem {base := some .rsp, disp := 8}), 5⟩ := rfl

theorem decode_66458917 :
    decode [0x66,0x45,0x89,0x17] = some ⟨.mov .w (.mem {base := some .r15}) (.reg .r10), 4⟩ := rfl

theorem decode_6645895f02 :
    decode [0x66,0x45,0x89,0x5f,0x02] = some ⟨.mov .w (.mem {base := some .r15, disp := 2}) (.reg .r11), 5⟩ := rfl

theorem decode_4983c704 :
    decode [0x49,0x83,0xc7,0x04] = some ⟨.bin .add .q (.reg .r15) (.imm 4), 4⟩ := rfl

theorem decode_4983fb0a :
    decode [0x49,0x83,0xfb,0x0a] = some ⟨.bin .cmp .q (.reg .r11) (.imm 10), 4⟩ := rfl

theorem decode_7536 :
    decode [0x75,0x36] = some ⟨.jcc .ne 54, 2⟩ := rfl

theorem decode_48b801015aa283010401 :
    decode [0x48,0xb8,0x01,0x01,0x5a,0xa2,0x83,0x01,0x04,0x01] = some ⟨.mov .q (.reg .rax) (.imm 73185158820921601), 10⟩ := rfl

theorem decode_4839442418 :
    decode [0x48,0x39,0x44,0x24,0x18] = some ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩ := rfl

theorem decode_7525 :
    decode [0x75,0x25] = some ⟨.jcc .ne 37, 2⟩ := rfl

theorem decode_42803c132b :
    decode [0x42,0x80,0x3c,0x13,0x2b] = some ⟨.bin .cmp .b (.mem {base := some .rbx, index := some .r10}) (.imm 43), 5⟩ := rfl

theorem decode_751e :
    decode [0x75,0x1e] = some ⟨.jcc .ne 30, 2⟩ := rfl

theorem decode_42807c130106 :
    decode [0x42,0x80,0x7c,0x13,0x01,0x06] = some ⟨.bin .cmp .b (.mem {base := some .rbx, index := some .r10, disp := 1}) (.imm 6), 6⟩ := rfl

theorem decode_7516 :
    decode [0x75,0x16] = some ⟨.jcc .ne 22, 2⟩ := rfl

theorem decode_4c2b442448 :
    decode [0x4c,0x2b,0x44,0x24,0x48] = some ⟨.bin .sub .q (.reg .r8) (.mem {base := some .rsp, disp := 72}), 5⟩ := rfl

theorem decode_4c2b4c2448 :
    decode [0x4c,0x2b,0x4c,0x24,0x48] = some ⟨.bin .sub .q (.reg .r9) (.mem {base := some .rsp, disp := 72}), 5⟩ := rfl

theorem decode_4c89442450 :
    decode [0x4c,0x89,0x44,0x24,0x50] = some ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .r8), 5⟩ := rfl

theorem decode_4c894c2458 :
    decode [0x4c,0x89,0x4c,0x24,0x58] = some ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .r9), 5⟩ := rfl

theorem decode_eb51 :
    decode [0xeb,0x51] = some ⟨.jmp (.rel 81), 2⟩ := rfl

theorem decode_48837c241000 :
    decode [0x48,0x83,0x7c,0x24,0x10,0x00] = some ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 16}) (.imm 0), 6⟩ := rfl

theorem decode_7449 :
    decode [0x74,0x49] = some ⟨.jcc .e 73, 2⟩ := rfl

theorem decode_4983fb03 :
    decode [0x49,0x83,0xfb,0x03] = some ⟨.bin .cmp .q (.reg .r11) (.imm 3), 4⟩ := rfl

theorem decode_7561 :
    decode [0x75,0x61] = some ⟨.jcc .ne 97, 2⟩ := rfl

theorem decode_4901da :
    decode [0x49,0x01,0xda] = some ⟨.bin .add .q (.reg .r10) (.reg .rbx), 3⟩ := rfl

theorem decode_490fb602 :
    decode [0x49,0x0f,0xb6,0x02] = some ⟨.movx .zero .q .b .rax (.mem {base := some .r10}), 4⟩ := rfl

theorem decode_490fb64a01 :
    decode [0x49,0x0f,0xb6,0x4a,0x01] = some ⟨.movx .zero .q .b .rcx (.mem {base := some .r10, disp := 1}), 5⟩ := rfl

theorem decode_490fb65202 :
    decode [0x49,0x0f,0xb6,0x52,0x02] = some ⟨.movx .zero .q .b .rdx (.mem {base := some .r10, disp := 2}), 5⟩ := rfl

theorem decode_88442460 :
    decode [0x88,0x44,0x24,0x60] = some ⟨.mov .b (.mem {base := some .rsp, disp := 96}) (.reg .rax), 4⟩ := rfl

theorem decode_884c2461 :
    decode [0x88,0x4c,0x24,0x61] = some ⟨.mov .b (.mem {base := some .rsp, disp := 97}) (.reg .rcx), 4⟩ := rfl

theorem decode_88542462 :
    decode [0x88,0x54,0x24,0x62] = some ⟨.mov .b (.mem {base := some .rsp, disp := 98}) (.reg .rdx), 4⟩ := rfl

theorem decode_4c895c2468 :
    decode [0x4c,0x89,0x5c,0x24,0x68] = some ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .r11), 5⟩ := rfl

theorem decode_488d7c2460 :
    decode [0x48,0x8d,0x7c,0x24,0x60] = some ⟨.lea .q .rdi {base := some .rsp, disp := 96}, 5⟩ := rfl

theorem decode_488d742468 :
    decode [0x48,0x8d,0x74,0x24,0x68] = some ⟨.lea .q .rsi {base := some .rsp, disp := 104}, 5⟩ := rfl

theorem decode_488d542470 :
    decode [0x48,0x8d,0x54,0x24,0x70] = some ⟨.lea .q .rdx {base := some .rsp, disp := 112}, 5⟩ := rfl

theorem decode_e88bfcffff :
    decode [0xe8,0x8b,0xfc,0xff,0xff] = some ⟨.call (.rel (-885)), 5⟩ := rfl

theorem decode_7526 :
    decode [0x75,0x26] = some ⟨.jcc .ne 38, 2⟩ := rfl

theorem decode_48837c247000 :
    decode [0x48,0x83,0x7c,0x24,0x70,0x00] = some ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 112}) (.imm 0), 6⟩ := rfl

theorem decode_741e :
    decode [0x74,0x1e] = some ⟨.jcc .e 30, 2⟩ := rfl

theorem decode_4c89ed :
    decode [0x4c,0x89,0xed] = some ⟨.mov .q (.reg .rbp) (.reg .r13), 3⟩ := rfl

theorem decode_e94cfdffff :
    decode [0xe9,0x4c,0xfd,0xff,0xff] = some ⟨.jmp (.rel (-692)), 5⟩ := rfl

theorem decode_4c8b442450 :
    decode [0x4c,0x8b,0x44,0x24,0x50] = some ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 80}), 5⟩ := rfl

theorem decode_4c8b4c2458 :
    decode [0x4c,0x8b,0x4c,0x24,0x58] = some ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 88}), 5⟩ := rfl

theorem decode_4d85c0 :
    decode [0x4d,0x85,0xc0] = some ⟨.bin .test .q (.reg .r8) (.reg .r8), 3⟩ := rfl

theorem decode_7407 :
    decode [0x74,0x07] = some ⟨.jcc .e 7, 2⟩ := rfl

theorem decode_b901000000 :
    decode [0xb9,0x01,0x00,0x00,0x00] = some ⟨.mov .d (.reg .rcx) (.imm 1), 5⟩ := rfl

theorem decode_eb08 :
    decode [0xeb,0x08] = some ⟨.jmp (.rel 8), 2⟩ := rfl

theorem decode_4531c0 :
    decode [0x45,0x31,0xc0] = some ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩ := rfl

theorem decode_4531c9 :
    decode [0x45,0x31,0xc9] = some ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩ := rfl

theorem decode_49890e :
    decode [0x49,0x89,0x0e] = some ⟨.mov .q (.mem {base := some .r14}) (.reg .rcx), 3⟩ := rfl

theorem decode_4d894608 :
    decode [0x4d,0x89,0x46,0x08] = some ⟨.mov .q (.mem {base := some .r14, disp := 8}) (.reg .r8), 4⟩ := rfl

theorem decode_4d894e10 :
    decode [0x4d,0x89,0x4e,0x10] = some ⟨.mov .q (.mem {base := some .r14, disp := 16}) (.reg .r9), 4⟩ := rfl

theorem decode_31c0 :
    decode [0x31,0xc0] = some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl

theorem decode_4881c418050000 :
    decode [0x48,0x81,0xc4,0x18,0x05,0x00,0x00] = some ⟨.bin .add .q (.reg .rsp) (.imm 1304), 7⟩ := rfl

theorem decode_415f :
    decode [0x41,0x5f] = some ⟨.pop .q (.reg .r15), 2⟩ := rfl

theorem decode_415e :
    decode [0x41,0x5e] = some ⟨.pop .q (.reg .r14), 2⟩ := rfl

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

end Quic.CertExts.X86_64
