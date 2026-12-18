import Expected.QuicRecordSentX86Program
namespace Quic.RecordSent.X86_64
open X86

theorem decode_53 :
    decode [0x53] = some ⟨.push .q (.reg .rbx), 1⟩ := rfl

theorem decode_55 :
    decode [0x55] = some ⟨.push .q (.reg .rbp), 1⟩ := rfl

theorem decode_4154 :
    decode [0x41,0x54] = some ⟨.push .q (.reg .r12), 2⟩ := rfl

theorem decode_4155 :
    decode [0x41,0x55] = some ⟨.push .q (.reg .r13), 2⟩ := rfl

theorem decode_4883ec28 :
    decode [0x48,0x83,0xec,0x28] = some ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩ := rfl

theorem decode_4889fb :
    decode [0x48,0x89,0xfb] = some ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ := rfl

theorem decode_4889f5 :
    decode [0x48,0x89,0xf5] = some ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ := rfl

theorem decode_4c8b6500 :
    decode [0x4c,0x8b,0x65,0x00] = some ⟨.mov .q (.reg .r12) (.mem {base := some .rbp}), 4⟩ := rfl

theorem decode_4901dc :
    decode [0x49,0x01,0xdc] = some ⟨.bin .add .q (.reg .r12) (.reg .rbx), 3⟩ := rfl

theorem decode_4c89e7 :
    decode [0x4c,0x89,0xe7] = some ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩ := rfl

theorem decode_498db424a8080000 :
    decode [0x49,0x8d,0xb4,0x24,0xa8,0x08,0x00,0x00] = some ⟨.lea .q .rsi {base := some .r12, disp := 2216}, 8⟩ := rfl

theorem decode_488d542408 :
    decode [0x48,0x8d,0x54,0x24,0x08] = some ⟨.lea .q .rdx {base := some .rsp, disp := 8}, 5⟩ := rfl

theorem decode_e8a4ffffff :
    decode [0xe8,0xa4,0xff,0xff,0xff] = some ⟨.call (.rel (-92)), 5⟩ := rfl

theorem decode_488b442408 :
    decode [0x48,0x8b,0x44,0x24,0x08] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩ := rfl

theorem decode_4801d8 :
    decode [0x48,0x01,0xd8] = some ⟨.bin .add .q (.reg .rax) (.reg .rbx), 3⟩ := rfl

theorem decode_498b8c24a8080000 :
    decode [0x49,0x8b,0x8c,0x24,0xa8,0x08,0x00,0x00] = some ⟨.mov .q (.reg .rcx) (.mem {base := some .r12, disp := 2216}), 8⟩ := rfl

theorem decode_4883c101 :
    decode [0x48,0x83,0xc1,0x01] = some ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩ := rfl

theorem decode_49898c24a8080000 :
    decode [0x49,0x89,0x8c,0x24,0xa8,0x08,0x00,0x00] = some ⟨.mov .q (.mem {base := some .r12, disp := 2216}) (.reg .rcx), 8⟩ := rfl

theorem decode_488b4d08 :
    decode [0x48,0x8b,0x4d,0x08] = some ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 8}), 4⟩ := rfl

theorem decode_488908 :
    decode [0x48,0x89,0x08] = some ⟨.mov .q (.mem {base := some .rax}) (.reg .rcx), 3⟩ := rfl

theorem decode_488b8bd0000000 :
    decode [0x48,0x8b,0x8b,0xd0,0x00,0x00,0x00] = some ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, disp := 208}), 7⟩ := rfl

theorem decode_48894808 :
    decode [0x48,0x89,0x48,0x08] = some ⟨.mov .q (.mem {base := some .rax, disp := 8}) (.reg .rcx), 4⟩ := rfl

theorem decode_4c8b6d18 :
    decode [0x4c,0x8b,0x6d,0x18] = some ⟨.mov .q (.reg .r13) (.mem {base := some .rbp, disp := 24}), 4⟩ := rfl

theorem decode_488b5520 :
    decode [0x48,0x8b,0x55,0x20] = some ⟨.mov .q (.reg .rdx) (.mem {base := some .rbp, disp := 32}), 4⟩ := rfl

theorem decode_4889d1 :
    decode [0x48,0x89,0xd1] = some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ := rfl

theorem decode_48c1e108 :
    decode [0x48,0xc1,0xe1,0x08] = some ⟨.shift .shl .q (.reg .rcx) (.imm8 8), 4⟩ := rfl

theorem decode_4c01e9 :
    decode [0x4c,0x01,0xe9] = some ⟨.bin .add .q (.reg .rcx) (.reg .r13), 3⟩ := rfl

theorem decode_48034d10 :
    decode [0x48,0x03,0x4d,0x10] = some ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rbp, disp := 16}), 4⟩ := rfl

theorem decode_48c1e110 :
    decode [0x48,0xc1,0xe1,0x10] = some ⟨.shift .shl .q (.reg .rcx) (.imm8 16), 4⟩ := rfl

theorem decode_48034d28 :
    decode [0x48,0x03,0x4d,0x28] = some ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rbp, disp := 40}), 4⟩ := rfl

theorem decode_48894810 :
    decode [0x48,0x89,0x48,0x10] = some ⟨.mov .q (.mem {base := some .rax, disp := 16}) (.reg .rcx), 4⟩ := rfl

theorem decode_488d7818 :
    decode [0x48,0x8d,0x78,0x18] = some ⟨.lea .q .rdi {base := some .rax, disp := 24}, 4⟩ := rfl

theorem decode_488d7530 :
    decode [0x48,0x8d,0x75,0x30] = some ⟨.lea .q .rsi {base := some .rbp, disp := 48}, 4⟩ := rfl

theorem decode_48c1e204 :
    decode [0x48,0xc1,0xe2,0x04] = some ⟨.shift .shl .q (.reg .rdx) (.imm8 4), 4⟩ := rfl

theorem decode_4889542410 :
    decode [0x48,0x89,0x54,0x24,0x10] = some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩ := rfl

theorem decode_488d542410 :
    decode [0x48,0x8d,0x54,0x24,0x10] = some ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩ := rfl

theorem decode_e8f15affff :
    decode [0xe8,0xf1,0x5a,0xff,0xff] = some ⟨.call (.rel (-42255)), 5⟩ := rfl

theorem decode_49f7c504000000 :
    decode [0x49,0xf7,0xc5,0x04,0x00,0x00,0x00] = some ⟨.bin .test .q (.reg .r13) (.imm 4), 7⟩ := rfl

theorem decode_7414 :
    decode [0x74,0x14] = some ⟨.jcc .e 20, 2⟩ := rfl

theorem decode_498b8c24b0080000 :
    decode [0x49,0x8b,0x8c,0x24,0xb0,0x08,0x00,0x00] = some ⟨.mov .q (.reg .rcx) (.mem {base := some .r12, disp := 2224}), 8⟩ := rfl

theorem decode_49898c24b0080000 :
    decode [0x49,0x89,0x8c,0x24,0xb0,0x08,0x00,0x00] = some ⟨.mov .q (.mem {base := some .r12, disp := 2224}) (.reg .rcx), 8⟩ := rfl

theorem decode_49f7c502000000 :
    decode [0x49,0xf7,0xc5,0x02,0x00,0x00,0x00] = some ⟨.bin .test .q (.reg .r13) (.imm 2), 7⟩ := rfl

theorem decode_7442 :
    decode [0x74,0x42] = some ⟨.jcc .e 66, 2⟩ := rfl

theorem decode_488d7d10 :
    decode [0x48,0x8d,0x7d,0x10] = some ⟨.lea .q .rdi {base := some .rbp, disp := 16}, 4⟩ := rfl

theorem decode_488d742408 :
    decode [0x48,0x8d,0x74,0x24,0x08] = some ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩ := rfl

theorem decode_e87df7ffff :
    decode [0xe8,0x7d,0xf7,0xff,0xff] = some ⟨.call (.rel (-2179)), 5⟩ := rfl

theorem decode_4c01e0 :
    decode [0x4c,0x01,0xe0] = some ⟨.bin .add .q (.reg .rax) (.reg .r12), 3⟩ := rfl

theorem decode_488b88e8010000 :
    decode [0x48,0x8b,0x88,0xe8,0x01,0x00,0x00] = some ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 488}), 7⟩ := rfl

theorem decode_488988e8010000 :
    decode [0x48,0x89,0x88,0xe8,0x01,0x00,0x00] = some ⟨.mov .q (.mem {base := some .rax, disp := 488}) (.reg .rcx), 7⟩ := rfl

theorem decode_48894840 :
    decode [0x48,0x89,0x48,0x40] = some ⟨.mov .q (.mem {base := some .rax, disp := 64}) (.reg .rcx), 4⟩ := rfl

theorem decode_488db3d0000000 :
    decode [0x48,0x8d,0xb3,0xd0,0x00,0x00,0x00] = some ⟨.lea .q .rsi {base := some .rbx, disp := 208}, 7⟩ := rfl

theorem decode_e8190d0000 :
    decode [0xe8,0x19,0x0d,0x00,0x00] = some ⟨.call (.rel 3353), 5⟩ := rfl

theorem decode_31c0 :
    decode [0x31,0xc0] = some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl

theorem decode_4883c428 :
    decode [0x48,0x83,0xc4,0x28] = some ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ := rfl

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

end Quic.RecordSent.X86_64
