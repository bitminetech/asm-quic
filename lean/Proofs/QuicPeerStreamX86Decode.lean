import Expected.QuicPeerStreamX86Program
namespace Quic.PeerStream.X86_64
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

theorem decode_4989d5 :
    decode [0x49,0x89,0xd5] = some ⟨.mov .q (.reg .r13) (.reg .rdx), 3⟩ := rfl

theorem decode_488b1e :
    decode [0x48,0x8b,0x1e] = some ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩ := rfl

theorem decode_48891c24 :
    decode [0x48,0x89,0x1c,0x24] = some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rbx), 4⟩ := rfl

theorem decode_4801fb :
    decode [0x48,0x01,0xfb] = some ⟨.bin .add .q (.reg .rbx) (.reg .rdi), 3⟩ := rfl

theorem decode_488b6e08 :
    decode [0x48,0x8b,0x6e,0x08] = some ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi, disp := 8}), 4⟩ := rfl

theorem decode_31c9 :
    decode [0x31,0xc9] = some ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ := rfl

theorem decode_40f6c502 :
    decode [0x40,0xf6,0xc5,0x02] = some ⟨.bin .test .b (.reg .rbp) (.imm 2), 4⟩ := rfl

theorem decode_7546 :
    decode [0x75,0x46] = some ⟨.jcc .ne 70, 2⟩ := rfl

theorem decode_488d5608 :
    decode [0x48,0x8d,0x56,0x08] = some ⟨.lea .q .rdx {base := some .rsi, disp := 8}, 4⟩ := rfl

theorem decode_488db388080000 :
    decode [0x48,0x8d,0xb3,0x88,0x08,0x00,0x00] = some ⟨.lea .q .rsi {base := some .rbx, disp := 2184}, 7⟩ := rfl

theorem decode_488d4c2408 :
    decode [0x48,0x8d,0x4c,0x24,0x08] = some ⟨.lea .q .rcx {base := some .rsp, disp := 8}, 5⟩ := rfl

theorem decode_e8b1f7ffff :
    decode [0xe8,0xb1,0xf7,0xff,0xff] = some ⟨.call (.rel (-2127)), 5⟩ := rfl

theorem decode_488b4c2408 :
    decode [0x48,0x8b,0x4c,0x24,0x08] = some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}), 5⟩ := rfl

theorem decode_4883f9ff :
    decode [0x48,0x83,0xf9,0xff] = some ⟨.bin .cmp .q (.reg .rcx) (.imm (-1)), 4⟩ := rfl

theorem decode_0f858b000000 :
    decode [0x0f,0x85,0x8b,0x00,0x00,0x00] = some ⟨.jcc .ne 139, 6⟩ := rfl

theorem decode_4989ec :
    decode [0x49,0x89,0xec] = some ⟨.mov .q (.reg .r12) (.reg .rbp), 3⟩ := rfl

theorem decode_49c1ec02 :
    decode [0x49,0xc1,0xec,0x02] = some ⟨.shift .shr .q (.reg .r12) (.imm8 2), 4⟩ := rfl

theorem decode_83e501 :
    decode [0x83,0xe5,0x01] = some ⟨.bin .and .d (.reg .rbp) (.imm 1), 3⟩ := rfl

theorem decode_483b6b10 :
    decode [0x48,0x3b,0x6b,0x10] = some ⟨.bin .cmp .q (.reg .rbp) (.mem {base := some .rbx, disp := 16}), 4⟩ := rfl

theorem decode_7517 :
    decode [0x75,0x17] = some ⟨.jcc .ne 23, 2⟩ := rfl

theorem decode_4c3ba368080000 :
    decode [0x4c,0x3b,0xa3,0x68,0x08,0x00,0x00] = some ⟨.bin .cmp .q (.reg .r12) (.mem {base := some .rbx, disp := 2152}), 7⟩ := rfl

theorem decode_7270 :
    decode [0x72,0x70] = some ⟨.jcc .b 112, 2⟩ := rfl

theorem decode_b805000000 :
    decode [0xb8,0x05,0x00,0x00,0x00] = some ⟨.mov .d (.reg .rax) (.imm 5), 5⟩ := rfl

theorem decode_eb69 :
    decode [0xeb,0x69] = some ⟨.jmp (.rel 105), 2⟩ := rfl

theorem decode_b804000000 :
    decode [0xb8,0x04,0x00,0x00,0x00] = some ⟨.mov .d (.reg .rax) (.imm 4), 5⟩ := rfl

theorem decode_eb62 :
    decode [0xeb,0x62] = some ⟨.jmp (.rel 98), 2⟩ := rfl

theorem decode_4c3ba378080000 :
    decode [0x4c,0x3b,0xa3,0x78,0x08,0x00,0x00] = some ⟨.bin .cmp .q (.reg .r12) (.mem {base := some .rbx, disp := 2168}), 7⟩ := rfl

theorem decode_73f0 :
    decode [0x73,0xf0] = some ⟨.jcc .ae (-16), 2⟩ := rfl

theorem decode_4c8bb370080000 :
    decode [0x4c,0x8b,0xb3,0x70,0x08,0x00,0x00] = some ⟨.mov .q (.reg .r14) (.mem {base := some .rbx, disp := 2160}), 7⟩ := rfl

theorem decode_4d39f4 :
    decode [0x4d,0x39,0xf4] = some ⟨.bin .cmp .q (.reg .r12) (.reg .r14), 3⟩ := rfl

theorem decode_724d :
    decode [0x72,0x4d] = some ⟨.jcc .b 77, 2⟩ := rfl

theorem decode_4a8d44b500 :
    decode [0x4a,0x8d,0x44,0xb5,0x00] = some ⟨.lea .q .rax {base := some .rbp, index := some .r14, scale := .s4}, 5⟩ := rfl

theorem decode_4889442408 :
    decode [0x48,0x89,0x44,0x24,0x08] = some ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩ := rfl

theorem decode_48c744241000000000 :
    decode [0x48,0xc7,0x44,0x24,0x10,0x00,0x00,0x00,0x00] = some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 0), 9⟩ := rfl

theorem decode_4c89ff :
    decode [0x4c,0x89,0xff] = some ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩ := rfl

theorem decode_4889e6 :
    decode [0x48,0x89,0xe6] = some ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩ := rfl

theorem decode_e806f5ffff :
    decode [0xe8,0x06,0xf5,0xff,0xff] = some ⟨.call (.rel (-2810)), 5⟩ := rfl

theorem decode_4885c0 :
    decode [0x48,0x85,0xc0] = some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ := rfl

theorem decode_7523 :
    decode [0x75,0x23] = some ⟨.jcc .ne 35, 2⟩ := rfl

theorem decode_49ffc6 :
    decode [0x49,0xff,0xc6] = some ⟨.un .inc .q (.reg .r14), 3⟩ := rfl

theorem decode_4c89b370080000 :
    decode [0x4c,0x89,0xb3,0x70,0x08,0x00,0x00] = some ⟨.mov .q (.mem {base := some .rbx, disp := 2160}) (.reg .r14), 7⟩ := rfl

theorem decode_73ce :
    decode [0x73,0xce] = some ⟨.jcc .ae (-50), 2⟩ := rfl

theorem decode_48698b8808000060010000 :
    decode [0x48,0x69,0x8b,0x88,0x08,0x00,0x00,0x60,0x01,0x00,0x00] = some ⟨.imulr .q .rcx (.mem {base := some .rbx, disp := 2184}) (some 352), 11⟩ := rfl

theorem decode_49038fa0030000 :
    decode [0x49,0x03,0x8f,0xa0,0x03,0x00,0x00] = some ⟨.bin .add .q (.reg .rcx) (.mem {base := some .r15, disp := 928}), 7⟩ := rfl

theorem decode_eb07 :
    decode [0xeb,0x07] = some ⟨.jmp (.rel 7), 2⟩ := rfl

theorem decode_b801000000 :
    decode [0xb8,0x01,0x00,0x00,0x00] = some ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ := rfl

theorem decode_49894500 :
    decode [0x49,0x89,0x45,0x00] = some ⟨.mov .q (.mem {base := some .r13}) (.reg .rax), 4⟩ := rfl

theorem decode_49894d08 :
    decode [0x49,0x89,0x4d,0x08] = some ⟨.mov .q (.mem {base := some .r13, disp := 8}) (.reg .rcx), 4⟩ := rfl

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

end Quic.PeerStream.X86_64
