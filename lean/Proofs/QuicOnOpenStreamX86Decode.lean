import Expected.QuicOnOpenStreamX86Program
namespace Quic.OnOpenStream.X86_64
open X86

theorem decode_53 :
    decode [0x53] = some ⟨.push .q (.reg .rbx), 1⟩ := rfl

theorem decode_55 :
    decode [0x55] = some ⟨.push .q (.reg .rbp), 1⟩ := rfl

theorem decode_4883ec48 :
    decode [0x48,0x83,0xec,0x48] = some ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩ := rfl

theorem decode_48893c24 :
    decode [0x48,0x89,0x3c,0x24] = some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩ := rfl

theorem decode_4889f3 :
    decode [0x48,0x89,0xf3] = some ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩ := rfl

theorem decode_4889d5 :
    decode [0x48,0x89,0xd5] = some ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩ := rfl

theorem decode_488d7710 :
    decode [0x48,0x8d,0x77,0x10] = some ⟨.lea .q .rsi {base := some .rdi, disp := 16}, 4⟩ := rfl

theorem decode_4889df :
    decode [0x48,0x89,0xdf] = some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ := rfl

theorem decode_488d542408 :
    decode [0x48,0x8d,0x54,0x24,0x08] = some ⟨.lea .q .rdx {base := some .rsp, disp := 8}, 5⟩ := rfl

theorem decode_e84f4affff :
    decode [0xe8,0x4f,0x4a,0xff,0xff] = some ⟨.call (.rel (-46513)), 5⟩ := rfl

theorem decode_488b442408 :
    decode [0x48,0x8b,0x44,0x24,0x08] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩ := rfl

theorem decode_4885c0 :
    decode [0x48,0x85,0xc0] = some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ := rfl

theorem decode_7441 :
    decode [0x74,0x41] = some ⟨.jcc .e 65, 2⟩ := rfl

theorem decode_48837c030802 :
    decode [0x48,0x83,0x7c,0x03,0x08,0x02] = some ⟨.bin .cmp .q (.mem {base := some .rbx, index := some .rax, disp := 8}) (.imm 2), 6⟩ := rfl

theorem decode_7539 :
    decode [0x75,0x39] = some ⟨.jcc .ne 57, 2⟩ := rfl

theorem decode_48c7c0ffffffff :
    decode [0x48,0xc7,0xc0,0xff,0xff,0xff,0xff] = some ⟨.mov .q (.reg .rax) (.imm (-1)), 7⟩ := rfl

theorem decode_4889442410 :
    decode [0x48,0x89,0x44,0x24,0x10] = some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩ := rfl

theorem decode_488b0c24 :
    decode [0x48,0x8b,0x0c,0x24] = some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩ := rfl

theorem decode_488b4918 :
    decode [0x48,0x8b,0x49,0x18] = some ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx, disp := 24}), 4⟩ := rfl

theorem decode_48894c2418 :
    decode [0x48,0x89,0x4c,0x24,0x18] = some ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rcx), 5⟩ := rfl

theorem decode_488d742408 :
    decode [0x48,0x8d,0x74,0x24,0x08] = some ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩ := rfl

theorem decode_e8b7fcffff :
    decode [0xe8,0xb7,0xfc,0xff,0xff] = some ⟨.call (.rel (-841)), 5⟩ := rfl

theorem decode_85c0 :
    decode [0x85,0xc0] = some ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ := rfl

theorem decode_750f :
    decode [0x75,0x0f] = some ⟨.jcc .ne 15, 2⟩ := rfl

theorem decode_e826ffffff :
    decode [0xe8,0x26,0xff,0xff,0xff] = some ⟨.call (.rel (-218)), 5⟩ := rfl

theorem decode_eb49 :
    decode [0xeb,0x49] = some ⟨.jmp (.rel 73), 2⟩ := rfl

theorem decode_bf06000000 :
    decode [0xbf,0x06,0x00,0x00,0x00] = some ⟨.mov .d (.reg .rdi) (.imm 6), 5⟩ := rfl

theorem decode_be28000000 :
    decode [0xbe,0x28,0x00,0x00,0x00] = some ⟨.mov .d (.reg .rsi) (.imm 40), 5⟩ := rfl

theorem decode_48897c2420 :
    decode [0x48,0x89,0x7c,0x24,0x20] = some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩ := rfl

theorem decode_4889742428 :
    decode [0x48,0x89,0x74,0x24,0x28] = some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rsi), 5⟩ := rfl

theorem decode_4889ef :
    decode [0x48,0x89,0xef] = some ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ := rfl

theorem decode_488d742420 :
    decode [0x48,0x8d,0x74,0x24,0x20] = some ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ := rfl

theorem decode_488d542430 :
    decode [0x48,0x8d,0x54,0x24,0x30] = some ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ := rfl

theorem decode_e81e49ffff :
    decode [0xe8,0x1e,0x49,0xff,0xff] = some ⟨.call (.rel (-46818)), 5⟩ := rfl

theorem decode_751e :
    decode [0x75,0x1e] = some ⟨.jcc .ne 30, 2⟩ := rfl

theorem decode_488b442430 :
    decode [0x48,0x8b,0x44,0x24,0x30] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 48}), 5⟩ := rfl

theorem decode_4801e8 :
    decode [0x48,0x01,0xe8] = some ⟨.bin .add .q (.reg .rax) (.reg .rbp), 3⟩ := rfl

theorem decode_488b5110 :
    decode [0x48,0x8b,0x51,0x10] = some ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 16}), 4⟩ := rfl

theorem decode_48895018 :
    decode [0x48,0x89,0x50,0x18] = some ⟨.mov .q (.mem {base := some .rax, disp := 24}) (.reg .rdx), 4⟩ := rfl

theorem decode_488b5118 :
    decode [0x48,0x8b,0x51,0x18] = some ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 24}), 4⟩ := rfl

theorem decode_48895020 :
    decode [0x48,0x89,0x50,0x20] = some ⟨.mov .q (.mem {base := some .rax, disp := 32}) (.reg .rdx), 4⟩ := rfl

theorem decode_31c0 :
    decode [0x31,0xc0] = some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl

theorem decode_4883c448 :
    decode [0x48,0x83,0xc4,0x48] = some ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩ := rfl

theorem decode_5d :
    decode [0x5d] = some ⟨.pop .q (.reg .rbp), 1⟩ := rfl

theorem decode_5b :
    decode [0x5b] = some ⟨.pop .q (.reg .rbx), 1⟩ := rfl

theorem decode_c3 :
    decode [0xc3] = some ⟨.ret, 1⟩ := rfl

end Quic.OnOpenStream.X86_64
