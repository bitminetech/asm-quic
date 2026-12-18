import Expected.QuicOnStopSendingX86Program
namespace Quic.OnStopSending.X86_64
open X86

theorem decode_53 :
    decode [0x53] = some ⟨.push .q (.reg .rbx), 1⟩ := rfl

theorem decode_55 :
    decode [0x55] = some ⟨.push .q (.reg .rbp), 1⟩ := rfl

theorem decode_4154 :
    decode [0x41,0x54] = some ⟨.push .q (.reg .r12), 2⟩ := rfl

theorem decode_4889fb :
    decode [0x48,0x89,0xfb] = some ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ := rfl

theorem decode_4889d5 :
    decode [0x48,0x89,0xd5] = some ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩ := rfl

theorem decode_4c8b6610 :
    decode [0x4c,0x8b,0x66,0x10] = some ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 16}), 4⟩ := rfl

theorem decode_e8ddfaffff :
    decode [0xe8,0xdd,0xfa,0xff,0xff] = some ⟨.call (.rel (-1315)), 5⟩ := rfl

theorem decode_488b4d08 :
    decode [0x48,0x8b,0x4d,0x08] = some ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 8}), 4⟩ := rfl

theorem decode_4885c9 :
    decode [0x48,0x85,0xc9] = some ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩ := rfl

theorem decode_743a :
    decode [0x74,0x3a] = some ⟨.jcc .e 58, 2⟩ := rfl

theorem decode_4801d9 :
    decode [0x48,0x01,0xd9] = some ⟨.bin .add .q (.reg .rcx) (.reg .rbx), 3⟩ := rfl

theorem decode_488b5130 :
    decode [0x48,0x8b,0x51,0x30] = some ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 48}), 4⟩ := rfl

theorem decode_f7c200080000 :
    decode [0xf7,0xc2,0x00,0x08,0x00,0x00] = some ⟨.bin .test .d (.reg .rdx) (.imm 2048), 6⟩ := rfl

theorem decode_752b :
    decode [0x75,0x2b] = some ⟨.jcc .ne 43, 2⟩ := rfl

theorem decode_4c896138 :
    decode [0x4c,0x89,0x61,0x38] = some ⟨.mov .q (.mem {base := some .rcx, disp := 56}) (.reg .r12), 4⟩ := rfl

theorem decode_4c896140 :
    decode [0x4c,0x89,0x61,0x40] = some ⟨.mov .q (.mem {base := some .rcx, disp := 64}) (.reg .r12), 4⟩ := rfl

theorem decode_4881ca000a0000 :
    decode [0x48,0x81,0xca,0x00,0x0a,0x00,0x00] = some ⟨.bin .or .q (.reg .rdx) (.imm 2560), 7⟩ := rfl

theorem decode_f7c200400000 :
    decode [0xf7,0xc2,0x00,0x40,0x00,0x00] = some ⟨.bin .test .d (.reg .rdx) (.imm 16384), 6⟩ := rfl

theorem decode_7504 :
    decode [0x75,0x04] = some ⟨.jcc .ne 4, 2⟩ := rfl

theorem decode_4883ca08 :
    decode [0x48,0x83,0xca,0x08] = some ⟨.bin .or .q (.reg .rdx) (.imm 8), 4⟩ := rfl

theorem decode_48895130 :
    decode [0x48,0x89,0x51,0x30] = some ⟨.mov .q (.mem {base := some .rcx, disp := 48}) (.reg .rdx), 4⟩ := rfl

theorem decode_4889df :
    decode [0x48,0x89,0xdf] = some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ := rfl

theorem decode_488d7508 :
    decode [0x48,0x8d,0x75,0x08] = some ⟨.lea .q .rsi {base := some .rbp, disp := 8}, 4⟩ := rfl

theorem decode_e80af6ffff :
    decode [0xe8,0x0a,0xf6,0xff,0xff] = some ⟨.call (.rel (-2550)), 5⟩ := rfl

theorem decode_415c :
    decode [0x41,0x5c] = some ⟨.pop .q (.reg .r12), 2⟩ := rfl

theorem decode_5d :
    decode [0x5d] = some ⟨.pop .q (.reg .rbp), 1⟩ := rfl

theorem decode_5b :
    decode [0x5b] = some ⟨.pop .q (.reg .rbx), 1⟩ := rfl

theorem decode_c3 :
    decode [0xc3] = some ⟨.ret, 1⟩ := rfl

end Quic.OnStopSending.X86_64
