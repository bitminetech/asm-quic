import Expected.QuicStreamFreeX86Engine
namespace Quic.StreamFree.X86_64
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

theorem decode_4883ec48 :
    decode [0x48,0x83,0xec,0x48] = some ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩ := rfl

theorem decode_4989ff :
    decode [0x49,0x89,0xff] = some ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩ := rfl

theorem decode_488b06 :
    decode [0x48,0x8b,0x06] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ := rfl

theorem decode_498d2c07 :
    decode [0x49,0x8d,0x2c,0x07] = some ⟨.lea .q .rbp {base := some .r15, index := some .rax}, 4⟩ := rfl

theorem decode_4889ee :
    decode [0x48,0x89,0xee] = some ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩ := rfl

theorem decode_4883c608 :
    decode [0x48,0x83,0xc6,0x08] = some ⟨.bin .add .q (.reg .rsi) (.imm 8), 4⟩ := rfl

theorem decode_498dbf90030000 :
    decode [0x49,0x8d,0xbf,0x90,0x03,0x00,0x00] = some ⟨.lea .q .rdi {base := some .r15, disp := 912}, 7⟩ := rfl

theorem decode_488d542428 :
    decode [0x48,0x8d,0x54,0x24,0x28] = some ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩ := rfl

theorem decode_e8304effff :
    decode [0xe8,0x30,0x4e,0xff,0xff] = some ⟨.call (.rel (-45520)), 5⟩ := rfl

theorem decode_488b442428 :
    decode [0x48,0x8b,0x44,0x24,0x28] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ := rfl

theorem decode_498d0407 :
    decode [0x49,0x8d,0x04,0x07] = some ⟨.lea .q .rax {base := some .r15, index := some .rax}, 4⟩ := rfl

theorem decode_4989c4 :
    decode [0x49,0x89,0xc4] = some ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩ := rfl

theorem decode_488b7d48 :
    decode [0x48,0x8b,0x7d,0x48] = some ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 72}), 4⟩ := rfl

theorem decode_4885ff :
    decode [0x48,0x85,0xff] = some ⟨.bin .test .q (.reg .rdi) (.reg .rdi), 3⟩ := rfl

theorem decode_741c :
    decode [0x74,0x1c] = some ⟨.jcc .e 28, 2⟩ := rfl

theorem decode_498b043f :
    decode [0x49,0x8b,0x04,0x3f] = some ⟨.mov .q (.reg .rax) (.mem {base := some .r15, index := some .rdi}), 4⟩ := rfl

theorem decode_48894548 :
    decode [0x48,0x89,0x45,0x48] = some ⟨.mov .q (.mem {base := some .rbp, disp := 72}) (.reg .rax), 4⟩ := rfl

theorem decode_48897c2430 :
    decode [0x48,0x89,0x7c,0x24,0x30] = some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩ := rfl

theorem decode_488d742430 :
    decode [0x48,0x8d,0x74,0x24,0x30] = some ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩ := rfl

theorem decode_4c89ff :
    decode [0x4c,0x89,0xff] = some ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩ := rfl

theorem decode_e88148ffff :
    decode [0xe8,0x81,0x48,0xff,0xff] = some ⟨.call (.rel (-46975)), 5⟩ := rfl

theorem decode_ebdb :
    decode [0xeb,0xdb] = some ⟨.jmp (.rel (-37)), 2⟩ := rfl

theorem decode_488bbd30010000 :
    decode [0x48,0x8b,0xbd,0x30,0x01,0x00,0x00] = some ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 304}), 7⟩ := rfl

theorem decode_741f :
    decode [0x74,0x1f] = some ⟨.jcc .e 31, 2⟩ := rfl

theorem decode_48898530010000 :
    decode [0x48,0x89,0x85,0x30,0x01,0x00,0x00] = some ⟨.mov .q (.mem {base := some .rbp, disp := 304}) (.reg .rax), 7⟩ := rfl

theorem decode_e85648ffff :
    decode [0xe8,0x56,0x48,0xff,0xff] = some ⟨.call (.rel (-47018)), 5⟩ := rfl

theorem decode_ebd5 :
    decode [0xeb,0xd5] = some ⟨.jmp (.rel (-43)), 2⟩ := rfl

theorem decode_4889e8 :
    decode [0x48,0x89,0xe8] = some ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩ := rfl

theorem decode_4c29f8 :
    decode [0x4c,0x29,0xf8] = some ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩ := rfl

theorem decode_4889442420 :
    decode [0x48,0x89,0x44,0x24,0x20] = some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ := rfl

theorem decode_498dbfa0030000 :
    decode [0x49,0x8d,0xbf,0xa0,0x03,0x00,0x00] = some ⟨.lea .q .rdi {base := some .r15, disp := 928}, 7⟩ := rfl

theorem decode_488d742420 :
    decode [0x48,0x8d,0x74,0x24,0x20] = some ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ := rfl

theorem decode_e8f34dffff :
    decode [0xe8,0xf3,0x4d,0xff,0xff] = some ⟨.call (.rel (-45581)), 5⟩ := rfl

theorem decode_4c8b6c2428 :
    decode [0x4c,0x8b,0x6c,0x24,0x28] = some ⟨.mov .q (.reg .r13) (.mem {base := some .rsp, disp := 40}), 5⟩ := rfl

theorem decode_498b842488080000 :
    decode [0x49,0x8b,0x84,0x24,0x88,0x08,0x00,0x00] = some ⟨.mov .q (.reg .rax) (.mem {base := some .r12, disp := 2184}), 8⟩ := rfl

theorem decode_4c39e8 :
    decode [0x4c,0x39,0xe8] = some ⟨.bin .cmp .q (.reg .rax) (.reg .r13), 3⟩ := rfl

theorem decode_750e :
    decode [0x75,0x0e] = some ⟨.jcc .ne 14, 2⟩ := rfl

theorem decode_488b4d18 :
    decode [0x48,0x8b,0x4d,0x18] = some ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 24}), 4⟩ := rfl

theorem decode_49898c2488080000 :
    decode [0x49,0x89,0x8c,0x24,0x88,0x08,0x00,0x00] = some ⟨.mov .q (.mem {base := some .r12, disp := 2184}) (.reg .rcx), 8⟩ := rfl

theorem decode_eb43 :
    decode [0xeb,0x43] = some ⟨.jmp (.rel 67), 2⟩ := rfl

theorem decode_4883f8ff :
    decode [0x48,0x83,0xf8,0xff] = some ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩ := rfl

theorem decode_743d :
    decode [0x74,0x3d] = some ⟨.jcc .e 61, 2⟩ := rfl

theorem decode_4889c7 :
    decode [0x48,0x89,0xc7] = some ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩ := rfl

theorem decode_48897c2420 :
    decode [0x48,0x89,0x7c,0x24,0x20] = some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩ := rfl

theorem decode_e88f4dffff :
    decode [0xe8,0x8f,0x4d,0xff,0xff] = some ⟨.call (.rel (-45681)), 5⟩ := rfl

theorem decode_488b4818 :
    decode [0x48,0x8b,0x48,0x18] = some ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 24}), 4⟩ := rfl

theorem decode_4c39e9 :
    decode [0x4c,0x39,0xe9] = some ⟨.bin .cmp .q (.reg .rcx) (.reg .r13), 3⟩ := rfl

theorem decode_7405 :
    decode [0x74,0x05] = some ⟨.jcc .e 5, 2⟩ := rfl

theorem decode_4889c8 :
    decode [0x48,0x89,0xc8] = some ⟨.mov .q (.reg .rax) (.reg .rcx), 3⟩ := rfl

theorem decode_ebc5 :
    decode [0xeb,0xc5] = some ⟨.jmp (.rel (-59)), 2⟩ := rfl

theorem decode_48894818 :
    decode [0x48,0x89,0x48,0x18] = some ⟨.mov .q (.mem {base := some .rax, disp := 24}) (.reg .rcx), 4⟩ := rfl

theorem decode_c7450400000000 :
    decode [0xc7,0x45,0x04,0x00,0x00,0x00,0x00] = some ⟨.mov .d (.mem {base := some .rbp, disp := 4}) (.imm 0), 7⟩ := rfl

theorem decode_31c0 :
    decode [0x31,0xc0] = some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl

theorem decode_4883c448 :
    decode [0x48,0x83,0xc4,0x48] = some ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩ := rfl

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

end Quic.StreamFree.X86_64
