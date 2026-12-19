import Expected.QuicCryptoOutX86Program
namespace Quic.CryptoOut.X86_64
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

theorem decode_4989f5 :
    decode [0x49,0x89,0xf5] = some ⟨.mov .q (.reg .r13) (.reg .rsi), 3⟩ := rfl

theorem decode_4c8b22 :
    decode [0x4c,0x8b,0x22] = some ⟨.mov .q (.reg .r12) (.mem {base := some .rdx}), 3⟩ := rfl

theorem decode_4901dc :
    decode [0x49,0x01,0xdc] = some ⟨.bin .add .q (.reg .r12) (.reg .rbx), 3⟩ := rfl

theorem decode_488b6a08 :
    decode [0x48,0x8b,0x6a,0x08] = some ⟨.mov .q (.reg .rbp) (.mem {base := some .rdx, disp := 8}), 4⟩ := rfl

theorem decode_4801dd :
    decode [0x48,0x01,0xdd] = some ⟨.bin .add .q (.reg .rbp) (.reg .rbx), 3⟩ := rfl

theorem decode_488b5210 :
    decode [0x48,0x8b,0x52,0x10] = some ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx, disp := 16}), 4⟩ := rfl

theorem decode_48891424 :
    decode [0x48,0x89,0x14,0x24] = some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdx), 4⟩ := rfl

theorem decode_4881faf00f0000 :
    decode [0x48,0x81,0xfa,0xf0,0x0f,0x00,0x00] = some ⟨.bin .cmp .q (.reg .rdx) (.imm 4080), 7⟩ := rfl

theorem decode_0f87be000000 :
    decode [0x0f,0x87,0xbe,0x00,0x00,0x00] = some ⟨.jcc .a 190, 6⟩ := rfl

theorem decode_48c7c1101d0000 :
    decode [0x48,0xc7,0xc1,0x10,0x1d,0x00,0x00] = some ⟨.mov .q (.reg .rcx) (.imm 7440), 7⟩ := rfl

theorem decode_4829d1 :
    decode [0x48,0x29,0xd1] = some ⟨.bin .sub .q (.reg .rcx) (.reg .rdx), 3⟩ := rfl

theorem decode_48394d00 :
    decode [0x48,0x39,0x4d,0x00] = some ⟨.bin .cmp .q (.mem {base := some .rbp}) (.reg .rcx), 4⟩ := rfl

theorem decode_0f87aa000000 :
    decode [0x0f,0x87,0xaa,0x00,0x00,0x00] = some ⟨.jcc .a 170, 6⟩ := rfl

theorem decode_49833c2400 :
    decode [0x49,0x83,0x3c,0x24,0x00] = some ⟨.bin .cmp .q (.mem {base := some .r12}) (.imm 0), 5⟩ := rfl

theorem decode_753d :
    decode [0x75,0x3d] = some ⟨.jcc .ne 61, 2⟩ := rfl

theorem decode_48c7442410f00f0000 :
    decode [0x48,0xc7,0x44,0x24,0x10,0xf0,0x0f,0x00,0x00] = some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 4080), 9⟩ := rfl

theorem decode_4889df :
    decode [0x48,0x89,0xdf] = some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ := rfl

theorem decode_488d742410 :
    decode [0x48,0x8d,0x74,0x24,0x10] = some ⟨.lea .q .rsi {base := some .rsp, disp := 16}, 5⟩ := rfl

theorem decode_488d542418 :
    decode [0x48,0x8d,0x54,0x24,0x18] = some ⟨.lea .q .rdx {base := some .rsp, disp := 24}, 5⟩ := rfl

theorem decode_e848acffff :
    decode [0xe8,0x48,0xac,0xff,0xff] = some ⟨.call (.rel (-21432)), 5⟩ := rfl

theorem decode_488b442418 :
    decode [0x48,0x8b,0x44,0x24,0x18] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩ := rfl

theorem decode_4885c0 :
    decode [0x48,0x85,0xc0] = some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ := rfl

theorem decode_7477 :
    decode [0x74,0x77] = some ⟨.jcc .e 119, 2⟩ := rfl

theorem decode_49890424 :
    decode [0x49,0x89,0x04,0x24] = some ⟨.mov .q (.mem {base := some .r12}) (.reg .rax), 4⟩ := rfl

theorem decode_49c744240800000000 :
    decode [0x49,0xc7,0x44,0x24,0x08,0x00,0x00,0x00,0x00] = some ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.imm 0), 9⟩ := rfl

theorem decode_49c744241000000000 :
    decode [0x49,0xc7,0x44,0x24,0x10,0x00,0x00,0x00,0x00] = some ⟨.mov .q (.mem {base := some .r12, disp := 16}) (.imm 0), 9⟩ := rfl

theorem decode_eb11 :
    decode [0xeb,0x11] = some ⟨.jmp (.rel 17), 2⟩ := rfl

theorem decode_48c7c1f00f0000 :
    decode [0x48,0xc7,0xc1,0xf0,0x0f,0x00,0x00] = some ⟨.mov .q (.reg .rcx) (.imm 4080), 7⟩ := rfl

theorem decode_49394c2408 :
    decode [0x49,0x39,0x4c,0x24,0x08] = some ⟨.bin .cmp .q (.mem {base := some .r12, disp := 8}) (.reg .rcx), 5⟩ := rfl

theorem decode_7755 :
    decode [0x77,0x55] = some ⟨.jcc .a 85, 2⟩ := rfl

theorem decode_48c744240800000000 :
    decode [0x48,0xc7,0x44,0x24,0x08,0x00,0x00,0x00,0x00] = some ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 0), 9⟩ := rfl

theorem decode_4889ef :
    decode [0x48,0x89,0xef] = some ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ := rfl

theorem decode_4c89ee :
    decode [0x4c,0x89,0xee] = some ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩ := rfl

theorem decode_488d1424 :
    decode [0x48,0x8d,0x14,0x24] = some ⟨.lea .q .rdx {base := some .rsp}, 4⟩ := rfl

theorem decode_e8edf7ffff :
    decode [0xe8,0xed,0xf7,0xff,0xff] = some ⟨.call (.rel (-2067)), 5⟩ := rfl

theorem decode_498b3c24 :
    decode [0x49,0x8b,0x3c,0x24] = some ⟨.mov .q (.reg .rdi) (.mem {base := some .r12}), 4⟩ := rfl

theorem decode_4801df :
    decode [0x48,0x01,0xdf] = some ⟨.bin .add .q (.reg .rdi) (.reg .rbx), 3⟩ := rfl

theorem decode_498b4c2408 :
    decode [0x49,0x8b,0x4c,0x24,0x08] = some ⟨.mov .q (.reg .rcx) (.mem {base := some .r12, disp := 8}), 5⟩ := rfl

theorem decode_4801cf :
    decode [0x48,0x01,0xcf] = some ⟨.bin .add .q (.reg .rdi) (.reg .rcx), 3⟩ := rfl

theorem decode_488b1424 :
    decode [0x48,0x8b,0x14,0x24] = some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp}), 4⟩ := rfl

theorem decode_4801d1 :
    decode [0x48,0x01,0xd1] = some ⟨.bin .add .q (.reg .rcx) (.reg .rdx), 3⟩ := rfl

theorem decode_31c0 :
    decode [0x31,0xc0] = some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl

theorem decode_4839d0 :
    decode [0x48,0x39,0xd0] = some ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩ := rfl

theorem decode_7410 :
    decode [0x74,0x10] = some ⟨.jcc .e 16, 2⟩ := rfl

theorem decode_4d0fb6440500 :
    decode [0x4d,0x0f,0xb6,0x44,0x05,0x00] = some ⟨.movx .zero .q .b .r8 (.mem {base := some .r13, index := some .rax}), 6⟩ := rfl

theorem decode_44880407 :
    decode [0x44,0x88,0x04,0x07] = some ⟨.mov .b (.mem {base := some .rdi, index := some .rax}) (.reg .r8), 4⟩ := rfl

theorem decode_4883c001 :
    decode [0x48,0x83,0xc0,0x01] = some ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩ := rfl

theorem decode_ebeb :
    decode [0xeb,0xeb] = some ⟨.jmp (.rel (-21)), 2⟩ := rfl

theorem decode_49894c2408 :
    decode [0x49,0x89,0x4c,0x24,0x08] = some ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .rcx), 5⟩ := rfl

theorem decode_eb0c :
    decode [0xeb,0x0c] = some ⟨.jmp (.rel 12), 2⟩ := rfl

theorem decode_b802000000 :
    decode [0xb8,0x02,0x00,0x00,0x00] = some ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ := rfl

theorem decode_eb05 :
    decode [0xeb,0x05] = some ⟨.jmp (.rel 5), 2⟩ := rfl

theorem decode_b801000000 :
    decode [0xb8,0x01,0x00,0x00,0x00] = some ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ := rfl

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

end Quic.CryptoOut.X86_64
