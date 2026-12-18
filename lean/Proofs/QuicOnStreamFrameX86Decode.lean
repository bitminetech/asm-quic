import Expected.QuicOnStreamFrameX86Program
namespace Quic.OnStreamFrame.X86_64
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

theorem decode_4883ec28 :
    decode [0x48,0x83,0xec,0x28] = some ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩ := rfl

theorem decode_4989ff :
    decode [0x49,0x89,0xff] = some ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩ := rfl

theorem decode_4989f4 :
    decode [0x49,0x89,0xf4] = some ⟨.mov .q (.reg .r12) (.reg .rsi), 3⟩ := rfl

theorem decode_4989d5 :
    decode [0x49,0x89,0xd5] = some ⟨.mov .q (.reg .r13) (.reg .rdx), 3⟩ := rfl

theorem decode_4989ce :
    decode [0x49,0x89,0xce] = some ⟨.mov .q (.reg .r14) (.reg .rcx), 3⟩ := rfl

theorem decode_498b5c2410 :
    decode [0x49,0x8b,0x5c,0x24,0x10] = some ⟨.mov .q (.reg .rbx) (.mem {base := some .r12, disp := 16}), 5⟩ := rfl

theorem decode_49035c2418 :
    decode [0x49,0x03,0x5c,0x24,0x18] = some ⟨.bin .add .q (.reg .rbx) (.mem {base := some .r12, disp := 24}), 5⟩ := rfl

theorem decode_0f82a4000000 :
    decode [0x0f,0x82,0xa4,0x00,0x00,0x00] = some ⟨.jcc .b 164, 6⟩ := rfl

theorem decode_4889d8 :
    decode [0x48,0x89,0xd8] = some ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩ := rfl

theorem decode_48c1e83e :
    decode [0x48,0xc1,0xe8,0x3e] = some ⟨.shift .shr .q (.reg .rax) (.imm8 62), 4⟩ := rfl

theorem decode_0f8597000000 :
    decode [0x0f,0x85,0x97,0x00,0x00,0x00] = some ⟨.jcc .ne 151, 6⟩ := rfl

theorem decode_4c89f2 :
    decode [0x4c,0x89,0xf2] = some ⟨.mov .q (.reg .rdx) (.reg .r14), 3⟩ := rfl

theorem decode_e8f1fdffff :
    decode [0xe8,0xf1,0xfd,0xff,0xff] = some ⟨.call (.rel (-527)), 5⟩ := rfl

theorem decode_498b6e08 :
    decode [0x49,0x8b,0x6e,0x08] = some ⟨.mov .q (.reg .rbp) (.mem {base := some .r14, disp := 8}), 4⟩ := rfl

theorem decode_4885ed :
    decode [0x48,0x85,0xed] = some ⟨.bin .test .q (.reg .rbp) (.reg .rbp), 3⟩ := rfl

theorem decode_0f8491000000 :
    decode [0x0f,0x84,0x91,0x00,0x00,0x00] = some ⟨.jcc .e 145, 6⟩ := rfl

theorem decode_4c01fd :
    decode [0x4c,0x01,0xfd] = some ⟨.bin .add .q (.reg .rbp) (.reg .r15), 3⟩ := rfl

theorem decode_48f7453000010000 :
    decode [0x48,0xf7,0x45,0x30,0x00,0x01,0x00,0x00] = some ⟨.bin .test .q (.mem {base := some .rbp, disp := 48}) (.imm 256), 8⟩ := rfl

theorem decode_0f8580000000 :
    decode [0x0f,0x85,0x80,0x00,0x00,0x00] = some ⟨.jcc .ne 128, 6⟩ := rfl

theorem decode_498b442428 :
    decode [0x49,0x8b,0x44,0x24,0x28] = some ⟨.mov .q (.reg .rax) (.mem {base := some .r12, disp := 40}), 5⟩ := rfl

theorem decode_48895c2410 :
    decode [0x48,0x89,0x5c,0x24,0x10] = some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rbx), 5⟩ := rfl

theorem decode_4889442418 :
    decode [0x48,0x89,0x44,0x24,0x18] = some ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩ := rfl

theorem decode_4889ef :
    decode [0x48,0x89,0xef] = some ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ := rfl

theorem decode_498b3424 :
    decode [0x49,0x8b,0x34,0x24] = some ⟨.mov .q (.reg .rsi) (.mem {base := some .r12}), 4⟩ := rfl

theorem decode_4c01fe :
    decode [0x4c,0x01,0xfe] = some ⟨.bin .add .q (.reg .rsi) (.reg .r15), 3⟩ := rfl

theorem decode_488d542410 :
    decode [0x48,0x8d,0x54,0x24,0x10] = some ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩ := rfl

theorem decode_4c89f1 :
    decode [0x4c,0x89,0xf1] = some ⟨.mov .q (.reg .rcx) (.reg .r14), 3⟩ := rfl

theorem decode_e8ddfeffff :
    decode [0xe8,0xdd,0xfe,0xff,0xff] = some ⟨.call (.rel (-291)), 5⟩ := rfl

theorem decode_49833e00 :
    decode [0x49,0x83,0x3e,0x00] = some ⟨.bin .cmp .q (.mem {base := some .r14}) (.imm 0), 4⟩ := rfl

theorem decode_7554 :
    decode [0x75,0x54] = some ⟨.jcc .ne 84, 2⟩ := rfl

theorem decode_488b8538010000 :
    decode [0x48,0x8b,0x85,0x38,0x01,0x00,0x00] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 312}), 7⟩ := rfl

theorem decode_498b542410 :
    decode [0x49,0x8b,0x54,0x24,0x10] = some ⟨.mov .q (.reg .rdx) (.mem {base := some .r12, disp := 16}), 5⟩ := rfl

theorem decode_4839d0 :
    decode [0x48,0x39,0xd0] = some ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩ := rfl

theorem decode_480f42c2 :
    decode [0x48,0x0f,0x42,0xc2] = some ⟨.cmov .b .q .rax (.reg .rdx), 4⟩ := rfl

theorem decode_4839d8 :
    decode [0x48,0x39,0xd8] = some ⟨.bin .cmp .q (.reg .rax) (.reg .rbx), 3⟩ := rfl

theorem decode_733c :
    decode [0x73,0x3c] = some ⟨.jcc .ae 60, 2⟩ := rfl

theorem decode_4889442408 :
    decode [0x48,0x89,0x44,0x24,0x08] = some ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩ := rfl

theorem decode_4829d0 :
    decode [0x48,0x29,0xd0] = some ⟨.bin .sub .q (.reg .rax) (.reg .rdx), 3⟩ := rfl

theorem decode_4903442420 :
    decode [0x49,0x03,0x44,0x24,0x20] = some ⟨.bin .add .q (.reg .rax) (.mem {base := some .r12, disp := 32}), 5⟩ := rfl

theorem decode_498b4608 :
    decode [0x49,0x8b,0x46,0x08] = some ⟨.mov .q (.reg .rax) (.mem {base := some .r14, disp := 8}), 4⟩ := rfl

theorem decode_48890424 :
    decode [0x48,0x89,0x04,0x24] = some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩ := rfl

theorem decode_4c89ff :
    decode [0x4c,0x89,0xff] = some ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩ := rfl

theorem decode_4889e6 :
    decode [0x48,0x89,0xe6] = some ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩ := rfl

theorem decode_4c89ea :
    decode [0x4c,0x89,0xea] = some ⟨.mov .q (.reg .rdx) (.reg .r13), 3⟩ := rfl

theorem decode_e824000000 :
    decode [0xe8,0x24,0x00,0x00,0x00] = some ⟨.call (.rel 36), 5⟩ := rfl

theorem decode_eb0f :
    decode [0xeb,0x0f] = some ⟨.jmp (.rel 15), 2⟩ := rfl

theorem decode_49c70603000000 :
    decode [0x49,0xc7,0x06,0x03,0x00,0x00,0x00] = some ⟨.mov .q (.mem {base := some .r14}) (.imm 3), 7⟩ := rfl

theorem decode_49c7460800000000 :
    decode [0x49,0xc7,0x46,0x08,0x00,0x00,0x00,0x00] = some ⟨.mov .q (.mem {base := some .r14, disp := 8}) (.imm 0), 8⟩ := rfl

theorem decode_31c0 :
    decode [0x31,0xc0] = some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl

theorem decode_4883c428 :
    decode [0x48,0x83,0xc4,0x28] = some ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ := rfl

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

end Quic.OnStreamFrame.X86_64
