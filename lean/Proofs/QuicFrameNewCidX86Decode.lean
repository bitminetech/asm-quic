import Expected.QuicFrameNewCidX86Program
namespace Quic.FrameNewCid.X86_64
open X86

theorem decode_53 :
    decode [0x53] = some ⟨.push .q (.reg .rbx), 1⟩ := rfl

theorem decode_55 :
    decode [0x55] = some ⟨.push .q (.reg .rbp), 1⟩ := rfl

theorem decode_4154 :
    decode [0x41,0x54] = some ⟨.push .q (.reg .r12), 2⟩ := rfl

theorem decode_4155 :
    decode [0x41,0x55] = some ⟨.push .q (.reg .r13), 2⟩ := rfl

theorem decode_4883ec58 :
    decode [0x48,0x83,0xec,0x58] = some ⟨.bin .sub .q (.reg .rsp) (.imm 88), 4⟩ := rfl

theorem decode_4889fb :
    decode [0x48,0x89,0xfb] = some ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ := rfl

theorem decode_4889d5 :
    decode [0x48,0x89,0xd5] = some ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩ := rfl

theorem decode_4989cc :
    decode [0x49,0x89,0xcc] = some ⟨.mov .q (.reg .r12) (.reg .rcx), 3⟩ := rfl

theorem decode_488b06 :
    decode [0x48,0x8b,0x06] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ := rfl

theorem decode_4c8b5608 :
    decode [0x4c,0x8b,0x56,0x08] = some ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 8}), 4⟩ := rfl

theorem decode_488b7610 :
    decode [0x48,0x8b,0x76,0x10] = some ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi, disp := 16}), 4⟩ := rfl

theorem decode_4889442420 :
    decode [0x48,0x89,0x44,0x24,0x20] = some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ := rfl

theorem decode_4889ef :
    decode [0x48,0x89,0xef] = some ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ := rfl

theorem decode_488d542428 :
    decode [0x48,0x8d,0x54,0x24,0x28] = some ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩ := rfl

theorem decode_41bb10000000 :
    decode [0x41,0xbb,0x10,0x00,0x00,0x00] = some ⟨.mov .d (.reg .r11) (.imm 16), 6⟩ := rfl

theorem decode_4939f2 :
    decode [0x49,0x39,0xf2] = some ⟨.bin .cmp .q (.reg .r10) (.reg .rsi), 3⟩ := rfl

theorem decode_0f8371020000 :
    decode [0x0f,0x83,0x71,0x02,0x00,0x00] = some ⟨.jcc .ae 625, 6⟩ := rfl

theorem decode_420fb60c17 :
    decode [0x42,0x0f,0xb6,0x0c,0x17] = some ⟨.movx .zero .d .b .rcx (.mem {base := some .rdi, index := some .r10}), 5⟩ := rfl

theorem decode_4189c9 :
    decode [0x41,0x89,0xc9] = some ⟨.mov .d (.reg .r9) (.reg .rcx), 3⟩ := rfl

theorem decode_c1e906 :
    decode [0xc1,0xe9,0x06] = some ⟨.shift .shr .d (.reg .rcx) (.imm8 6), 3⟩ := rfl

theorem decode_41b801000000 :
    decode [0x41,0xb8,0x01,0x00,0x00,0x00] = some ⟨.mov .d (.reg .r8) (.imm 1), 6⟩ := rfl

theorem decode_49d3e0 :
    decode [0x49,0xd3,0xe0] = some ⟨.shift .shl .q (.reg .r8) .cl, 3⟩ := rfl

theorem decode_4889f0 :
    decode [0x48,0x89,0xf0] = some ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩ := rfl

theorem decode_4c29d0 :
    decode [0x4c,0x29,0xd0] = some ⟨.bin .sub .q (.reg .rax) (.reg .r10), 3⟩ := rfl

theorem decode_4c39c0 :
    decode [0x4c,0x39,0xc0] = some ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩ := rfl

theorem decode_0f824e020000 :
    decode [0x0f,0x82,0x4e,0x02,0x00,0x00] = some ⟨.jcc .b 590, 6⟩ := rfl

theorem decode_4d01d0 :
    decode [0x4d,0x01,0xd0] = some ⟨.bin .add .q (.reg .r8) (.reg .r10), 3⟩ := rfl

theorem decode_4183e13f :
    decode [0x41,0x83,0xe1,0x3f] = some ⟨.bin .and .d (.reg .r9) (.imm 63), 4⟩ := rfl

theorem decode_49ffc2 :
    decode [0x49,0xff,0xc2] = some ⟨.un .inc .q (.reg .r10), 3⟩ := rfl

theorem decode_4d39c2 :
    decode [0x4d,0x39,0xc2] = some ⟨.bin .cmp .q (.reg .r10) (.reg .r8), 3⟩ := rfl

theorem decode_7311 :
    decode [0x73,0x11] = some ⟨.jcc .ae 17, 2⟩ := rfl

theorem decode_49c1e108 :
    decode [0x49,0xc1,0xe1,0x08] = some ⟨.shift .shl .q (.reg .r9) (.imm8 8), 4⟩ := rfl

theorem decode_4909c9 :
    decode [0x49,0x09,0xc9] = some ⟨.bin .or .q (.reg .r9) (.reg .rcx), 3⟩ := rfl

theorem decode_ebea :
    decode [0xeb,0xea] = some ⟨.jmp (.rel (-22)), 2⟩ := rfl

theorem decode_4c890a :
    decode [0x4c,0x89,0x0a] = some ⟨.mov .q (.mem {base := some .rdx}) (.reg .r9), 3⟩ := rfl

theorem decode_4883c208 :
    decode [0x48,0x83,0xc2,0x08] = some ⟨.bin .add .q (.reg .rdx) (.imm 8), 4⟩ := rfl

theorem decode_49d1eb :
    decode [0x49,0xd1,0xeb] = some ⟨.shift .shr .q (.reg .r11) (.imm8 1), 3⟩ := rfl

theorem decode_4983fb04 :
    decode [0x49,0x83,0xfb,0x04] = some ⟨.bin .cmp .q (.reg .r11) (.imm 4), 4⟩ := rfl

theorem decode_75a4 :
    decode [0x75,0xa4] = some ⟨.jcc .ne (-92), 2⟩ := rfl

theorem decode_4c8b6c2428 :
    decode [0x4c,0x8b,0x6c,0x24,0x28] = some ⟨.mov .q (.reg .r13) (.mem {base := some .rsp, disp := 40}), 5⟩ := rfl

theorem decode_488b7c2420 :
    decode [0x48,0x8b,0x7c,0x24,0x20] = some ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 32}), 5⟩ := rfl

theorem decode_4801fb :
    decode [0x48,0x01,0xfb] = some ⟨.bin .add .q (.reg .rbx) (.reg .rdi), 3⟩ := rfl

theorem decode_4d39cd :
    decode [0x4d,0x39,0xcd] = some ⟨.bin .cmp .q (.reg .r13) (.reg .r9), 3⟩ := rfl

theorem decode_0f8208020000 :
    decode [0x0f,0x82,0x08,0x02,0x00,0x00] = some ⟨.jcc .b 520, 6⟩ := rfl

theorem decode_0f83ff010000 :
    decode [0x0f,0x83,0xff,0x01,0x00,0x00] = some ⟨.jcc .ae 511, 6⟩ := rfl

theorem decode_420fb64c1500 :
    decode [0x42,0x0f,0xb6,0x4c,0x15,0x00] = some ⟨.movx .zero .d .b .rcx (.mem {base := some .rbp, index := some .r10}), 6⟩ := rfl

theorem decode_4885c9 :
    decode [0x48,0x85,0xc9] = some ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩ := rfl

theorem decode_0f84ed010000 :
    decode [0x0f,0x84,0xed,0x01,0x00,0x00] = some ⟨.jcc .e 493, 6⟩ := rfl

theorem decode_48c7c014000000 :
    decode [0x48,0xc7,0xc0,0x14,0x00,0x00,0x00] = some ⟨.mov .q (.reg .rax) (.imm 20), 7⟩ := rfl

theorem decode_4839c8 :
    decode [0x48,0x39,0xc8] = some ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩ := rfl

theorem decode_0f82dd010000 :
    decode [0x0f,0x82,0xdd,0x01,0x00,0x00] = some ⟨.jcc .b 477, 6⟩ := rfl

theorem decode_488d7110 :
    decode [0x48,0x8d,0x71,0x10] = some ⟨.lea .q .rsi {base := some .rcx, disp := 16}, 4⟩ := rfl

theorem decode_4839f0 :
    decode [0x48,0x39,0xf0] = some ⟨.bin .cmp .q (.reg .rax) (.reg .rsi), 3⟩ := rfl

theorem decode_0f82ca010000 :
    decode [0x0f,0x82,0xca,0x01,0x00,0x00] = some ⟨.jcc .b 458, 6⟩ := rfl

theorem decode_4c01d6 :
    decode [0x4c,0x01,0xd6] = some ⟨.bin .add .q (.reg .rsi) (.reg .r10), 3⟩ := rfl

theorem decode_4c01d5 :
    decode [0x4c,0x01,0xd5] = some ⟨.bin .add .q (.reg .rbp) (.reg .r10), 3⟩ := rfl

theorem decode_488b4368 :
    decode [0x48,0x8b,0x43,0x68] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 104}), 4⟩ := rfl

theorem decode_4885c0 :
    decode [0x48,0x85,0xc0] = some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ := rfl

theorem decode_0f8495010000 :
    decode [0x0f,0x84,0x95,0x01,0x00,0x00] = some ⟨.jcc .e 405, 6⟩ := rfl

theorem decode_488b93e0000000 :
    decode [0x48,0x8b,0x93,0xe0,0x00,0x00,0x00] = some ⟨.mov .q (.reg .rdx) (.mem {base := some .rbx, disp := 224}), 7⟩ := rfl

theorem decode_488b83d8000000 :
    decode [0x48,0x8b,0x83,0xd8,0x00,0x00,0x00] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 216}), 7⟩ := rfl

theorem decode_4939c1 :
    decode [0x49,0x39,0xc1] = some ⟨.bin .cmp .q (.reg .r9) (.reg .rax), 3⟩ := rfl

theorem decode_7303 :
    decode [0x73,0x03] = some ⟨.jcc .ae 3, 2⟩ := rfl

theorem decode_4989c1 :
    decode [0x49,0x89,0xc1] = some ⟨.mov .q (.reg .r9) (.reg .rax), 3⟩ := rfl

theorem decode_4c8b8388000000 :
    decode [0x4c,0x8b,0x83,0x88,0x00,0x00,0x00] = some ⟨.mov .q (.reg .r8) (.mem {base := some .rbx, disp := 136}), 7⟩ := rfl

theorem decode_4c8b9bc0000000 :
    decode [0x4c,0x8b,0x9b,0xc0,0x00,0x00,0x00] = some ⟨.mov .q (.reg .r11) (.mem {base := some .rbx, disp := 192}), 7⟩ := rfl

theorem decode_7317 :
    decode [0x73,0x17] = some ⟨.jcc .ae 23, 2⟩ := rfl

theorem decode_4883faff :
    decode [0x48,0x83,0xfa,0xff] = some ⟨.bin .cmp .q (.reg .rdx) (.imm (-1)), 4⟩ := rfl

theorem decode_7409 :
    decode [0x74,0x09] = some ⟨.jcc .e 9, 2⟩ := rfl

theorem decode_4c39ea :
    decode [0x4c,0x39,0xea] = some ⟨.bin .cmp .q (.reg .rdx) (.reg .r13), 3⟩ := rfl

theorem decode_0f8566010000 :
    decode [0x0f,0x85,0x66,0x01,0x00,0x00] = some ⟨.jcc .ne 358, 6⟩ := rfl

theorem decode_4c89ea :
    decode [0x4c,0x89,0xea] = some ⟨.mov .q (.reg .rdx) (.reg .r13), 3⟩ := rfl

theorem decode_e93e010000 :
    decode [0xe9,0x3e,0x01,0x00,0x00] = some ⟨.jmp (.rel 318), 5⟩ := rfl

theorem decode_4d39c8 :
    decode [0x4d,0x39,0xc8] = some ⟨.bin .cmp .q (.reg .r8) (.reg .r9), 3⟩ := rfl

theorem decode_0f838a000000 :
    decode [0x0f,0x83,0x8a,0x00,0x00,0x00] = some ⟨.jcc .ae 138, 6⟩ := rfl

theorem decode_4d39cb :
    decode [0x4d,0x39,0xcb] = some ⟨.bin .cmp .q (.reg .r11) (.reg .r9), 3⟩ := rfl

theorem decode_0f824c010000 :
    decode [0x0f,0x82,0x4c,0x01,0x00,0x00] = some ⟨.jcc .b 332, 6⟩ := rfl

theorem decode_4c39c2 :
    decode [0x4c,0x39,0xc2] = some ⟨.bin .cmp .q (.reg .rdx) (.reg .r8), 3⟩ := rfl

theorem decode_0f853d010000 :
    decode [0x0f,0x85,0x3d,0x01,0x00,0x00] = some ⟨.jcc .ne 317, 6⟩ := rfl

theorem decode_4c89c2 :
    decode [0x4c,0x89,0xc2] = some ⟨.mov .q (.reg .rdx) (.reg .r8), 3⟩ := rfl

theorem decode_488b4348 :
    decode [0x48,0x8b,0x43,0x48] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 72}), 4⟩ := rfl

theorem decode_480d00000100 :
    decode [0x48,0x0d,0x00,0x00,0x01,0x00] = some ⟨.bin .or .q (.reg .rax) (.imm 65536), 6⟩ := rfl

theorem decode_48894348 :
    decode [0x48,0x89,0x43,0x48] = some ⟨.mov .q (.mem {base := some .rbx, disp := 72}) (.reg .rax), 4⟩ := rfl

theorem decode_488d7b68 :
    decode [0x48,0x8d,0x7b,0x68] = some ⟨.lea .q .rdi {base := some .rbx, disp := 104}, 4⟩ := rfl

theorem decode_4983fbff :
    decode [0x49,0x83,0xfb,0xff] = some ⟨.bin .cmp .q (.reg .r11) (.imm (-1)), 4⟩ := rfl

theorem decode_0f849b000000 :
    decode [0x0f,0x84,0x9b,0x00,0x00,0x00] = some ⟨.jcc .e 155, 6⟩ := rfl

theorem decode_488b83a0000000 :
    decode [0x48,0x8b,0x83,0xa0,0x00,0x00,0x00] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 160}), 7⟩ := rfl

theorem decode_488907 :
    decode [0x48,0x89,0x07] = some ⟨.mov .q (.mem {base := some .rdi}) (.reg .rax), 3⟩ := rfl

theorem decode_488b83a8000000 :
    decode [0x48,0x8b,0x83,0xa8,0x00,0x00,0x00] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 168}), 7⟩ := rfl

theorem decode_48894708 :
    decode [0x48,0x89,0x47,0x08] = some ⟨.mov .q (.mem {base := some .rdi, disp := 8}) (.reg .rax), 4⟩ := rfl

theorem decode_488b83b0000000 :
    decode [0x48,0x8b,0x83,0xb0,0x00,0x00,0x00] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 176}), 7⟩ := rfl

theorem decode_48894710 :
    decode [0x48,0x89,0x47,0x10] = some ⟨.mov .q (.mem {base := some .rdi, disp := 16}) (.reg .rax), 4⟩ := rfl

theorem decode_488b83b8000000 :
    decode [0x48,0x8b,0x83,0xb8,0x00,0x00,0x00] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 184}), 7⟩ := rfl

theorem decode_48894718 :
    decode [0x48,0x89,0x47,0x18] = some ⟨.mov .q (.mem {base := some .rdi, disp := 24}) (.reg .rax), 4⟩ := rfl

theorem decode_488b83c0000000 :
    decode [0x48,0x8b,0x83,0xc0,0x00,0x00,0x00] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 192}), 7⟩ := rfl

theorem decode_48894720 :
    decode [0x48,0x89,0x47,0x20] = some ⟨.mov .q (.mem {base := some .rdi, disp := 32}) (.reg .rax), 4⟩ := rfl

theorem decode_488b83c8000000 :
    decode [0x48,0x8b,0x83,0xc8,0x00,0x00,0x00] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 200}), 7⟩ := rfl

theorem decode_48894728 :
    decode [0x48,0x89,0x47,0x28] = some ⟨.mov .q (.mem {base := some .rdi, disp := 40}) (.reg .rax), 4⟩ := rfl

theorem decode_488b83d0000000 :
    decode [0x48,0x8b,0x83,0xd0,0x00,0x00,0x00] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 208}), 7⟩ := rfl

theorem decode_48894730 :
    decode [0x48,0x89,0x47,0x30] = some ⟨.mov .q (.mem {base := some .rdi, disp := 48}) (.reg .rax), 4⟩ := rfl

theorem decode_4d39dd :
    decode [0x4d,0x39,0xdd] = some ⟨.bin .cmp .q (.reg .r13) (.reg .r11), 3⟩ := rfl

theorem decode_741e :
    decode [0x74,0x1e] = some ⟨.jcc .e 30, 2⟩ := rfl

theorem decode_eb41 :
    decode [0xeb,0x41] = some ⟨.jmp (.rel 65), 2⟩ := rfl

theorem decode_7327 :
    decode [0x73,0x27] = some ⟨.jcc .ae 39, 2⟩ := rfl

theorem decode_4c39da :
    decode [0x4c,0x39,0xda] = some ⟨.bin .cmp .q (.reg .rdx) (.reg .r11), 3⟩ := rfl

theorem decode_0f85b7000000 :
    decode [0x0f,0x85,0xb7,0x00,0x00,0x00] = some ⟨.jcc .ne 183, 6⟩ := rfl

theorem decode_4c89da :
    decode [0x4c,0x89,0xda] = some ⟨.mov .q (.reg .rdx) (.reg .r11), 3⟩ := rfl

theorem decode_4d39c5 :
    decode [0x4d,0x39,0xc5] = some ⟨.bin .cmp .q (.reg .r13) (.reg .r8), 3⟩ := rfl

theorem decode_7525 :
    decode [0x75,0x25] = some ⟨.jcc .ne 37, 2⟩ := rfl

theorem decode_48c7c0ffffffff :
    decode [0x48,0xc7,0xc0,0xff,0xff,0xff,0xff] = some ⟨.mov .q (.reg .rax) (.imm (-1)), 7⟩ := rfl

theorem decode_488983c0000000 :
    decode [0x48,0x89,0x83,0xc0,0x00,0x00,0x00] = some ⟨.mov .q (.mem {base := some .rbx, disp := 192}) (.reg .rax), 7⟩ := rfl

theorem decode_eb7f :
    decode [0xeb,0x7f] = some ⟨.jmp (.rel 127), 2⟩ := rfl

theorem decode_747a :
    decode [0x74,0x7a] = some ⟨.jcc .e 122, 2⟩ := rfl

theorem decode_7475 :
    decode [0x74,0x75] = some ⟨.jcc .e 117, 2⟩ := rfl

theorem decode_7405 :
    decode [0x74,0x05] = some ⟨.jcc .e 5, 2⟩ := rfl

theorem decode_e98a000000 :
    decode [0xe9,0x8a,0x00,0x00,0x00] = some ⟨.jmp (.rel 138), 5⟩ := rfl

theorem decode_488dbba0000000 :
    decode [0x48,0x8d,0xbb,0xa0,0x00,0x00,0x00] = some ⟨.lea .q .rdi {base := some .rbx, disp := 160}, 7⟩ := rfl

theorem decode_48890f :
    decode [0x48,0x89,0x0f] = some ⟨.mov .q (.mem {base := some .rdi}) (.reg .rcx), 3⟩ := rfl

theorem decode_48c7470800000000 :
    decode [0x48,0xc7,0x47,0x08,0x00,0x00,0x00,0x00] = some ⟨.mov .q (.mem {base := some .rdi, disp := 8}) (.imm 0), 8⟩ := rfl

theorem decode_48c7471000000000 :
    decode [0x48,0xc7,0x47,0x10,0x00,0x00,0x00,0x00] = some ⟨.mov .q (.mem {base := some .rdi, disp := 16}) (.imm 0), 8⟩ := rfl

theorem decode_48c7471800000000 :
    decode [0x48,0xc7,0x47,0x18,0x00,0x00,0x00,0x00] = some ⟨.mov .q (.mem {base := some .rdi, disp := 24}) (.imm 0), 8⟩ := rfl

theorem decode_4c896f20 :
    decode [0x4c,0x89,0x6f,0x20] = some ⟨.mov .q (.mem {base := some .rdi, disp := 32}) (.reg .r13), 4⟩ := rfl

theorem decode_488d7f08 :
    decode [0x48,0x8d,0x7f,0x08] = some ⟨.lea .q .rdi {base := some .rdi, disp := 8}, 4⟩ := rfl

theorem decode_49c7c200000000 :
    decode [0x49,0xc7,0xc2,0x00,0x00,0x00,0x00] = some ⟨.mov .q (.reg .r10) (.imm 0), 7⟩ := rfl

theorem decode_420fb6441500 :
    decode [0x42,0x0f,0xb6,0x44,0x15,0x00] = some ⟨.movx .zero .d .b .rax (.mem {base := some .rbp, index := some .r10}), 6⟩ := rfl

theorem decode_42880417 :
    decode [0x42,0x88,0x04,0x17] = some ⟨.mov .b (.mem {base := some .rdi, index := some .r10}) (.reg .rax), 4⟩ := rfl

theorem decode_4939ca :
    decode [0x49,0x39,0xca] = some ⟨.bin .cmp .q (.reg .r10) (.reg .rcx), 3⟩ := rfl

theorem decode_72ee :
    decode [0x72,0xee] = some ⟨.jcc .b (-18), 2⟩ := rfl

theorem decode_4801cd :
    decode [0x48,0x01,0xcd] = some ⟨.bin .add .q (.reg .rbp) (.reg .rcx), 3⟩ := rfl

theorem decode_488d7f20 :
    decode [0x48,0x8d,0x7f,0x20] = some ⟨.lea .q .rdi {base := some .rdi, disp := 32}, 4⟩ := rfl

theorem decode_48c7c110000000 :
    decode [0x48,0xc7,0xc1,0x10,0x00,0x00,0x00] = some ⟨.mov .q (.reg .rcx) (.imm 16), 7⟩ := rfl

theorem decode_4c898bd8000000 :
    decode [0x4c,0x89,0x8b,0xd8,0x00,0x00,0x00] = some ⟨.mov .q (.mem {base := some .rbx, disp := 216}) (.reg .r9), 7⟩ := rfl

theorem decode_488993e0000000 :
    decode [0x48,0x89,0x93,0xe0,0x00,0x00,0x00] = some ⟨.mov .q (.mem {base := some .rbx, disp := 224}) (.reg .rdx), 7⟩ := rfl

theorem decode_48c7c000000000 :
    decode [0x48,0xc7,0xc0,0x00,0x00,0x00,0x00] = some ⟨.mov .q (.reg .rax) (.imm 0), 7⟩ := rfl

theorem decode_eb10 :
    decode [0xeb,0x10] = some ⟨.jmp (.rel 16), 2⟩ := rfl

theorem decode_48c7c00a000000 :
    decode [0x48,0xc7,0xc0,0x0a,0x00,0x00,0x00] = some ⟨.mov .q (.reg .rax) (.imm 10), 7⟩ := rfl

theorem decode_eb07 :
    decode [0xeb,0x07] = some ⟨.jmp (.rel 7), 2⟩ := rfl

theorem decode_48c7c009000000 :
    decode [0x48,0xc7,0xc0,0x09,0x00,0x00,0x00] = some ⟨.mov .q (.reg .rax) (.imm 9), 7⟩ := rfl

theorem decode_49890424 :
    decode [0x49,0x89,0x04,0x24] = some ⟨.mov .q (.mem {base := some .r12}) (.reg .rax), 4⟩ := rfl

theorem decode_4989742408 :
    decode [0x49,0x89,0x74,0x24,0x08] = some ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .rsi), 5⟩ := rfl

theorem decode_48c7c002000000 :
    decode [0x48,0xc7,0xc0,0x02,0x00,0x00,0x00] = some ⟨.mov .q (.reg .rax) (.imm 2), 7⟩ := rfl

theorem decode_4883c458 :
    decode [0x48,0x83,0xc4,0x58] = some ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩ := rfl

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

end Quic.FrameNewCid.X86_64
