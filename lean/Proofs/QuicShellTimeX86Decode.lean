import Expected.QuicShellTimeX86Decoder

namespace Quic.ShellTime.X86_64
open X86

theorem decode_53 :
    decode [0x53] = some (.ordinary ⟨.push .q (.reg .rbx), 1⟩) := rfl

theorem decode_55 :
    decode [0x55] = some (.ordinary ⟨.push .q (.reg .rbp), 1⟩) := rfl

theorem decode_4154 :
    decode [0x41,0x54] = some (.ordinary ⟨.push .q (.reg .r12), 2⟩) := rfl

theorem decode_4155 :
    decode [0x41,0x55] = some (.ordinary ⟨.push .q (.reg .r13), 2⟩) := rfl

theorem decode_4156 :
    decode [0x41,0x56] = some (.ordinary ⟨.push .q (.reg .r14), 2⟩) := rfl

theorem decode_4157 :
    decode [0x41,0x57] = some (.ordinary ⟨.push .q (.reg .r15), 2⟩) := rfl

theorem decode_4883ec18 :
    decode [0x48,0x83,0xec,0x18] = some (.ordinary ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩) := rfl

theorem decode_4889fb :
    decode [0x48,0x89,0xfb] = some (.ordinary ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩) := rfl

theorem decode_bf01000000 :
    decode [0xbf,0x01,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rdi) (.imm 1), 5⟩) := rfl

theorem decode_488d3424 :
    decode [0x48,0x8d,0x34,0x24] = some (.ordinary ⟨.lea .q .rsi {base := some .rsp}, 4⟩) := rfl

theorem decode_b8e4000000 :
    decode [0xb8,0xe4,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rax) (.imm 228), 5⟩) := rfl

theorem decode_0f05 :
    decode [0x0f,0x05] = some .syscall := rfl

theorem decode_483d01f0ffff :
    decode [0x48,0x3d,0x01,0xf0,0xff,0xff] = some (.ordinary ⟨.bin .cmp .q (.reg .rax) (.imm (-4095)), 6⟩) := rfl

theorem decode_736d :
    decode [0x73,0x6d] = some (.ordinary ⟨.jcc .ae 109, 2⟩) := rfl

theorem decode_48690c2440420f00 :
    decode [0x48,0x69,0x0c,0x24,0x40,0x42,0x0f,0x00] = some (.ordinary ⟨.imulr .q .rcx (.mem {base := some .rsp}) (some 1000000), 8⟩) := rfl

theorem decode_488b442408 :
    decode [0x48,0x8b,0x44,0x24,0x08] = some (.ordinary ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩) := rfl

theorem decode_31d2 :
    decode [0x31,0xd2] = some (.ordinary ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩) := rfl

theorem decode_41b8e8030000 :
    decode [0x41,0xb8,0xe8,0x03,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .r8) (.imm 1000), 6⟩) := rfl

theorem decode_49f7f0 :
    decode [0x49,0xf7,0xf0] = some (.ordinary ⟨.muldiv .div .q (.reg .r8), 3⟩) := rfl

theorem decode_4801c8 :
    decode [0x48,0x01,0xc8] = some (.ordinary ⟨.bin .add .q (.reg .rax) (.reg .rcx), 3⟩) := rfl

theorem decode_488903 :
    decode [0x48,0x89,0x03] = some (.ordinary ⟨.mov .q (.mem {base := some .rbx}) (.reg .rax), 3⟩) := rfl

theorem decode_bf00000000 :
    decode [0xbf,0x00,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rdi) (.imm 0), 5⟩) := rfl

theorem decode_7337 :
    decode [0x73,0x37] = some (.ordinary ⟨.jcc .ae 55, 2⟩) := rfl

theorem decode_488b0424 :
    decode [0x48,0x8b,0x04,0x24] = some (.ordinary ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩) := rfl

theorem decode_48894308 :
    decode [0x48,0x89,0x43,0x08] = some (.ordinary ⟨.mov .q (.mem {base := some .rbx, disp := 8}) (.reg .rax), 4⟩) := rfl

theorem decode_31ed :
    decode [0x31,0xed] = some (.ordinary ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩) := rfl

theorem decode_4883fd20 :
    decode [0x48,0x83,0xfd,0x20] = some (.ordinary ⟨.bin .cmp .q (.reg .rbp) (.imm 32), 4⟩) := rfl

theorem decode_7320 :
    decode [0x73,0x20] = some (.ordinary ⟨.jcc .ae 32, 2⟩) := rfl

theorem decode_488d7c2b10 :
    decode [0x48,0x8d,0x7c,0x2b,0x10] = some (.ordinary ⟨.lea .q .rdi {base := some .rbx, index := some .rbp, disp := 16}, 5⟩) := rfl

theorem decode_be20000000 :
    decode [0xbe,0x20,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rsi) (.imm 32), 5⟩) := rfl

theorem decode_4829ee :
    decode [0x48,0x29,0xee] = some (.ordinary ⟨.bin .sub .q (.reg .rsi) (.reg .rbp), 3⟩) := rfl

theorem decode_b83e010000 :
    decode [0xb8,0x3e,0x01,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rax) (.imm 318), 5⟩) := rfl

theorem decode_4885c0 :
    decode [0x48,0x85,0xc0] = some (.ordinary ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩) := rfl

theorem decode_7e0c :
    decode [0x7e,0x0c] = some (.ordinary ⟨.jcc .le 12, 2⟩) := rfl

theorem decode_4801c5 :
    decode [0x48,0x01,0xc5] = some (.ordinary ⟨.bin .add .q (.reg .rbp) (.reg .rax), 3⟩) := rfl

theorem decode_ebda :
    decode [0xeb,0xda] = some (.ordinary ⟨.jmp (.rel (-38)), 2⟩) := rfl

theorem decode_b800000000 :
    decode [0xb8,0x00,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rax) (.imm 0), 5⟩) := rfl

theorem decode_eb05 :
    decode [0xeb,0x05] = some (.ordinary ⟨.jmp (.rel 5), 2⟩) := rfl

theorem decode_b809000000 :
    decode [0xb8,0x09,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rax) (.imm 9), 5⟩) := rfl

theorem decode_4883c418 :
    decode [0x48,0x83,0xc4,0x18] = some (.ordinary ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩) := rfl

theorem decode_415f :
    decode [0x41,0x5f] = some (.ordinary ⟨.pop .q (.reg .r15), 2⟩) := rfl

theorem decode_415e :
    decode [0x41,0x5e] = some (.ordinary ⟨.pop .q (.reg .r14), 2⟩) := rfl

theorem decode_415d :
    decode [0x41,0x5d] = some (.ordinary ⟨.pop .q (.reg .r13), 2⟩) := rfl

theorem decode_415c :
    decode [0x41,0x5c] = some (.ordinary ⟨.pop .q (.reg .r12), 2⟩) := rfl

theorem decode_5d :
    decode [0x5d] = some (.ordinary ⟨.pop .q (.reg .rbp), 1⟩) := rfl

theorem decode_5b :
    decode [0x5b] = some (.ordinary ⟨.pop .q (.reg .rbx), 1⟩) := rfl

theorem decode_c3 :
    decode [0xc3] = some (.ordinary ⟨.ret, 1⟩) := rfl

theorem decode_4883ec48 :
    decode [0x48,0x83,0xec,0x48] = some (.ordinary ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩) := rfl

theorem decode_488b2e :
    decode [0x48,0x8b,0x2e] = some (.ordinary ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi}), 3⟩) := rfl

theorem decode_488d742430 :
    decode [0x48,0x8d,0x74,0x24,0x30] = some (.ordinary ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩) := rfl

theorem decode_0f8591000000 :
    decode [0x0f,0x85,0x91,0x00,0x00,0x00] = some (.ordinary ⟨.jcc .ne 145, 6⟩) := rfl

theorem decode_48694c243040420f00 :
    decode [0x48,0x69,0x4c,0x24,0x30,0x40,0x42,0x0f,0x00] = some (.ordinary ⟨.imulr .q .rcx (.mem {base := some .rsp, disp := 48}) (some 1000000), 9⟩) := rfl

theorem decode_488b442438 :
    decode [0x48,0x8b,0x44,0x24,0x38] = some (.ordinary ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩) := rfl

theorem decode_4801c1 :
    decode [0x48,0x01,0xc1] = some (.ordinary ⟨.bin .add .q (.reg .rcx) (.reg .rax), 3⟩) := rfl

theorem decode_4889e8 :
    decode [0x48,0x89,0xe8] = some (.ordinary ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩) := rfl

theorem decode_4829c8 :
    decode [0x48,0x29,0xc8] = some (.ordinary ⟨.bin .sub .q (.reg .rax) (.reg .rcx), 3⟩) := rfl

theorem decode_7302 :
    decode [0x73,0x02] = some (.ordinary ⟨.jcc .ae 2, 2⟩) := rfl

theorem decode_31c0 :
    decode [0x31,0xc0] = some (.ordinary ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩) := rfl

theorem decode_483d00879303 :
    decode [0x48,0x3d,0x00,0x87,0x93,0x03] = some (.ordinary ⟨.bin .cmp .q (.reg .rax) (.imm 60000000), 6⟩) := rfl

theorem decode_7205 :
    decode [0x72,0x05] = some (.ordinary ⟨.jcc .b 5, 2⟩) := rfl

theorem decode_b800879303 :
    decode [0xb8,0x00,0x87,0x93,0x03] = some (.ordinary ⟨.mov .d (.reg .rax) (.imm 60000000), 5⟩) := rfl

theorem decode_b940420f00 :
    decode [0xb9,0x40,0x42,0x0f,0x00] = some (.ordinary ⟨.mov .d (.reg .rcx) (.imm 1000000), 5⟩) := rfl

theorem decode_48f7f1 :
    decode [0x48,0xf7,0xf1] = some (.ordinary ⟨.muldiv .div .q (.reg .rcx), 3⟩) := rfl

theorem decode_4889442420 :
    decode [0x48,0x89,0x44,0x24,0x20] = some (.ordinary ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩) := rfl

theorem decode_4869d2e8030000 :
    decode [0x48,0x69,0xd2,0xe8,0x03,0x00,0x00] = some (.ordinary ⟨.imulr .q .rdx (.reg .rdx) (some 1000), 7⟩) := rfl

theorem decode_4889542428 :
    decode [0x48,0x89,0x54,0x24,0x28] = some (.ordinary ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩) := rfl

theorem decode_4c8b6308 :
    decode [0x4c,0x8b,0x63,0x08] = some (.ordinary ⟨.mov .q (.reg .r12) (.mem {base := some .rbx, disp := 8}), 4⟩) := rfl

theorem decode_4531ed :
    decode [0x45,0x31,0xed] = some (.ordinary ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩) := rfl

theorem decode_4d39e5 :
    decode [0x4d,0x39,0xe5] = some (.ordinary ⟨.bin .cmp .q (.reg .r13) (.reg .r12), 3⟩) := rfl

theorem decode_731b :
    decode [0x73,0x1b] = some (.ordinary ⟨.jcc .ae 27, 2⟩) := rfl

theorem decode_496bc528 :
    decode [0x49,0x6b,0xc5,0x28] = some (.ordinary ⟨.imulr .q .rax (.reg .r13) (some 40), 4⟩) := rfl

theorem decode_488b440310 :
    decode [0x48,0x8b,0x44,0x03,0x10] = some (.ordinary ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, index := some .rax, disp := 16}), 5⟩) := rfl

theorem decode_428904ec :
    decode [0x42,0x89,0x04,0xec] = some (.ordinary ⟨.mov .d (.mem {base := some .rsp, index := some .r13, scale := .s8}) (.reg .rax), 4⟩) := rfl

theorem decode_42c744ec0401000000 :
    decode [0x42,0xc7,0x44,0xec,0x04,0x01,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.mem {base := some .rsp, index := some .r13, scale := .s8, disp := 4}) (.imm 1), 9⟩) := rfl

theorem decode_49ffc5 :
    decode [0x49,0xff,0xc5] = some (.ordinary ⟨.un .inc .q (.reg .r13), 3⟩) := rfl

theorem decode_ebe0 :
    decode [0xeb,0xe0] = some (.ordinary ⟨.jmp (.rel (-32)), 2⟩) := rfl

theorem decode_488d3c24 :
    decode [0x48,0x8d,0x3c,0x24] = some (.ordinary ⟨.lea .q .rdi {base := some .rsp}, 4⟩) := rfl

theorem decode_4c89e6 :
    decode [0x4c,0x89,0xe6] = some (.ordinary ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩) := rfl

theorem decode_488d542420 :
    decode [0x48,0x8d,0x54,0x24,0x20] = some (.ordinary ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩) := rfl

theorem decode_4531d2 :
    decode [0x45,0x31,0xd2] = some (.ordinary ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩) := rfl

theorem decode_41b808000000 :
    decode [0x41,0xb8,0x08,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .r8) (.imm 8), 6⟩) := rfl

theorem decode_b80f010000 :
    decode [0xb8,0x0f,0x01,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rax) (.imm 271), 5⟩) := rfl

theorem decode_4883c448 :
    decode [0x48,0x83,0xc4,0x48] = some (.ordinary ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩) := rfl

theorem decode_4883ec08 :
    decode [0x48,0x83,0xec,0x08] = some (.ordinary ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩) := rfl

theorem decode_bf06000000 :
    decode [0xbf,0x06,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rdi) (.imm 6), 5⟩) := rfl

theorem decode_e86ba10000 :
    decode [0xe8,0x6b,0xa1,0x00,0x00] = some (.ordinary ⟨.call (.rel 41323), 5⟩) := rfl

theorem decode_7443 :
    decode [0x74,0x43] = some (.ordinary ⟨.jcc .e 67, 2⟩) := rfl

theorem decode_b9e8030000 :
    decode [0xb9,0xe8,0x03,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rcx) (.imm 1000), 5⟩) := rfl

theorem decode_e84fa10000 :
    decode [0xe8,0x4f,0xa1,0x00,0x00] = some (.ordinary ⟨.call (.rel 41295), 5⟩) := rfl

theorem decode_7427 :
    decode [0x74,0x27] = some (.ordinary ⟨.jcc .e 39, 2⟩) := rfl

theorem decode_b900ca9a3b :
    decode [0xb9,0x00,0xca,0x9a,0x3b] = some (.ordinary ⟨.mov .d (.reg .rcx) (.imm 1000000000), 5⟩) := rfl

theorem decode_488d7b10 :
    decode [0x48,0x8d,0x7b,0x10] = some (.ordinary ⟨.lea .q .rdi {base := some .rbx, disp := 16}, 4⟩) := rfl

theorem decode_e828a10000 :
    decode [0xe8,0x28,0xa1,0x00,0x00] = some (.ordinary ⟨.call (.rel 41256), 5⟩) := rfl

theorem decode_85c0 :
    decode [0x85,0xc0] = some (.ordinary ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩) := rfl

theorem decode_7507 :
    decode [0x75,0x07] = some (.ordinary ⟨.jcc .ne 7, 2⟩) := rfl

theorem decode_4883c408 :
    decode [0x48,0x83,0xc4,0x08] = some (.ordinary ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩) := rfl

theorem decode_ff25cc750000 :
    decode [0xff,0x25,0xcc,0x75,0x00,0x00] = some (.ordinary ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30156})), 6⟩) := rfl

theorem decode_ff25ca750000 :
    decode [0xff,0x25,0xca,0x75,0x00,0x00] = some (.ordinary ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30154})), 6⟩) := rfl

theorem decode_4883ec28 :
    decode [0x48,0x83,0xec,0x28] = some (.ordinary ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩) := rfl

theorem decode_e808a20000 :
    decode [0xe8,0x08,0xa2,0x00,0x00] = some (.ordinary ⟨.call (.rel 41480), 5⟩) := rfl

theorem decode_746c :
    decode [0x74,0x6c] = some (.ordinary ⟨.jcc .e 108, 2⟩) := rfl

theorem decode_4889e9 :
    decode [0x48,0x89,0xe9] = some (.ordinary ⟨.mov .q (.reg .rcx) (.reg .rbp), 3⟩) := rfl

theorem decode_4829c1 :
    decode [0x48,0x29,0xc1] = some (.ordinary ⟨.bin .sub .q (.reg .rcx) (.reg .rax), 3⟩) := rfl

theorem decode_31c9 :
    decode [0x31,0xc9] = some (.ordinary ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩) := rfl

theorem decode_4881f900879303 :
    decode [0x48,0x81,0xf9,0x00,0x87,0x93,0x03] = some (.ordinary ⟨.bin .cmp .q (.reg .rcx) (.imm 60000000), 7⟩) := rfl

theorem decode_b900879303 :
    decode [0xb9,0x00,0x87,0x93,0x03] = some (.ordinary ⟨.mov .d (.reg .rcx) (.imm 60000000), 5⟩) := rfl

theorem decode_488d81e7030000 :
    decode [0x48,0x8d,0x81,0xe7,0x03,0x00,0x00] = some (.ordinary ⟨.lea .q .rax {base := some .rcx, disp := 999}, 7⟩) := rfl

theorem decode_4989c6 :
    decode [0x49,0x89,0xc6] = some (.ordinary ⟨.mov .q (.reg .r14) (.reg .rax), 3⟩) := rfl

theorem decode_4489e6 :
    decode [0x44,0x89,0xe6] = some (.ordinary ⟨.mov .d (.reg .rsi) (.reg .r12), 3⟩) := rfl

theorem decode_4489f2 :
    decode [0x44,0x89,0xf2] = some (.ordinary ⟨.mov .d (.reg .rdx) (.reg .r14), 3⟩) := rfl

theorem decode_e89da10000 :
    decode [0xe8,0x9d,0xa1,0x00,0x00] = some (.ordinary ⟨.call (.rel 41373), 5⟩) := rfl

theorem decode_4883c428 :
    decode [0x48,0x83,0xc4,0x28] = some (.ordinary ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩) := rfl

theorem decode_ff25ce750000 :
    decode [0xff,0x25,0xce,0x75,0x00,0x00] = some (.ordinary ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30158})), 6⟩) := rfl

theorem decode_488d3b :
    decode [0x48,0x8d,0x3b] = some (.ordinary ⟨.lea .q .rdi {base := some .rbx}, 3⟩) := rfl

theorem decode_e867fbffff :
    decode [0xe8,0x67,0xfb,0xff,0xff] = some (.ordinary ⟨.call (.rel (-1177)), 5⟩) := rfl

theorem decode_488d4c2420 :
    decode [0x48,0x8d,0x4c,0x24,0x20] = some (.ordinary ⟨.lea .q .rcx {base := some .rsp, disp := 32}, 5⟩) := rfl

theorem decode_e8dd0b0000 :
    decode [0xe8,0xdd,0x0b,0x00,0x00] = some (.ordinary ⟨.call (.rel 3037), 5⟩) := rfl

theorem decode_488b442420 :
    decode [0x48,0x8b,0x44,0x24,0x20] = some (.ordinary ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩) := rfl

theorem decode_48b900803ed5deb19d01 :
    decode [0x48,0xb9,0x00,0x80,0x3e,0xd5,0xde,0xb1,0x9d,0x01] = some (.ordinary ⟨.mov .q (.reg .rcx) (.imm 116444736000000000), 10⟩) := rfl

theorem decode_b980969800 :
    decode [0xb9,0x80,0x96,0x98,0x00] = some (.ordinary ⟨.mov .d (.reg .rcx) (.imm 10000000), 5⟩) := rfl

theorem decode_488d5310 :
    decode [0x48,0x8d,0x53,0x10] = some (.ordinary ⟨.lea .q .rdx {base := some .rbx, disp := 16}, 4⟩) := rfl

theorem decode_41b820000000 :
    decode [0x41,0xb8,0x20,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .r8) (.imm 32), 6⟩) := rfl

theorem decode_41b902000000 :
    decode [0x41,0xb9,0x02,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .r9) (.imm 2), 6⟩) := rfl

theorem decode_e8b60b0000 :
    decode [0xe8,0xb6,0x0b,0x00,0x00] = some (.ordinary ⟨.call (.rel 2998), 5⟩) := rfl

theorem decode_ff2572140000 :
    decode [0xff,0x25,0x72,0x14,0x00,0x00] = some (.ordinary ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5234})), 6⟩) := rfl

theorem decode_ff250a150000 :
    decode [0xff,0x25,0x0a,0x15,0x00,0x00] = some (.ordinary ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5386})), 6⟩) := rfl

theorem decode_4883ec78 :
    decode [0x48,0x83,0xec,0x78] = some (.ordinary ⟨.bin .sub .q (.reg .rsp) (.imm 120), 4⟩) := rfl

theorem decode_488d7c2430 :
    decode [0x48,0x8d,0x7c,0x24,0x30] = some (.ordinary ⟨.lea .q .rdi {base := some .rsp, disp := 48}, 5⟩) := rfl

theorem decode_e812fcffff :
    decode [0xe8,0x12,0xfc,0xff,0xff] = some (.ordinary ⟨.call (.rel (-1006)), 5⟩) := rfl

theorem decode_482b4c2430 :
    decode [0x48,0x2b,0x4c,0x24,0x30] = some (.ordinary ⟨.bin .sub .q (.reg .rcx) (.mem {base := some .rsp, disp := 48}), 5⟩) := rfl

theorem decode_7322 :
    decode [0x73,0x22] = some (.ordinary ⟨.jcc .ae 34, 2⟩) := rfl

theorem decode_4c89e9 :
    decode [0x4c,0x89,0xe9] = some (.ordinary ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩) := rfl

theorem decode_48c1e104 :
    decode [0x48,0xc1,0xe1,0x04] = some (.ordinary ⟨.shift .shl .q (.reg .rcx) (.imm8 4), 4⟩) := rfl

theorem decode_4889440c30 :
    decode [0x48,0x89,0x44,0x0c,0x30] = some (.ordinary ⟨.mov .q (.mem {base := some .rsp, index := some .rcx, disp := 48}) (.reg .rax), 5⟩) := rfl

theorem decode_c7440c3800010000 :
    decode [0xc7,0x44,0x0c,0x38,0x00,0x01,0x00,0x00] = some (.ordinary ⟨.mov .d (.mem {base := some .rsp, index := some .rcx, disp := 56}) (.imm 256), 8⟩) := rfl

theorem decode_ebd9 :
    decode [0xeb,0xd9] = some (.ordinary ⟨.jmp (.rel (-39)), 2⟩) := rfl

theorem decode_4d85e4 :
    decode [0x4d,0x85,0xe4] = some (.ordinary ⟨.bin .test .q (.reg .r12) (.reg .r12), 3⟩) := rfl

theorem decode_7415 :
    decode [0x74,0x15] = some (.ordinary ⟨.jcc .e 21, 2⟩) := rfl

theorem decode_488d4c2430 :
    decode [0x48,0x8d,0x4c,0x24,0x30] = some (.ordinary ⟨.lea .q .rcx {base := some .rsp, disp := 48}, 5⟩) := rfl

theorem decode_4489e2 :
    decode [0x44,0x89,0xe2] = some (.ordinary ⟨.mov .d (.reg .rdx) (.reg .r12), 3⟩) := rfl

theorem decode_4589f0 :
    decode [0x45,0x89,0xf0] = some (.ordinary ⟨.mov .d (.reg .r8) (.reg .r14), 3⟩) := rfl

theorem decode_e8110c0000 :
    decode [0xe8,0x11,0x0c,0x00,0x00] = some (.ordinary ⟨.call (.rel 3089), 5⟩) := rfl

theorem decode_83f8ff :
    decode [0x83,0xf8,0xff] = some (.ordinary ⟨.bin .cmp .d (.reg .rax) (.imm (-1)), 3⟩) := rfl

theorem decode_7508 :
    decode [0x75,0x08] = some (.ordinary ⟨.jcc .ne 8, 2⟩) := rfl

theorem decode_4489f1 :
    decode [0x44,0x89,0xf1] = some (.ordinary ⟨.mov .d (.reg .rcx) (.reg .r14), 3⟩) := rfl

theorem decode_e8240b0000 :
    decode [0xe8,0x24,0x0b,0x00,0x00] = some (.ordinary ⟨.call (.rel 2852), 5⟩) := rfl

theorem decode_4883c478 :
    decode [0x48,0x83,0xc4,0x78] = some (.ordinary ⟨.bin .add .q (.reg .rsp) (.imm 120), 4⟩) := rfl

theorem decode_ff25d2140000 :
    decode [0xff,0x25,0xd2,0x14,0x00,0x00] = some (.ordinary ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5330})), 6⟩) := rfl

theorem decode_ff2582150000 :
    decode [0xff,0x25,0x82,0x15,0x00,0x00] = some (.ordinary ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5506})), 6⟩) := rfl

end Quic.ShellTime.X86_64
