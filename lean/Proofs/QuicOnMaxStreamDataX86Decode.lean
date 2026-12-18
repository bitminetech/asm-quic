import Expected.QuicOnMaxStreamDataX86Program
namespace Quic.OnMaxStreamData.X86_64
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

theorem decode_e87dfaffff :
    decode [0xe8,0x7d,0xfa,0xff,0xff] = some ⟨.call (.rel (-1411)), 5⟩ := rfl

theorem decode_488b4d08 :
    decode [0x48,0x8b,0x4d,0x08] = some ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 8}), 4⟩ := rfl

theorem decode_4885c9 :
    decode [0x48,0x85,0xc9] = some ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩ := rfl

theorem decode_7412 :
    decode [0x74,0x12] = some ⟨.jcc .e 18, 2⟩ := rfl

theorem decode_4801d9 :
    decode [0x48,0x01,0xd9] = some ⟨.bin .add .q (.reg .rcx) (.reg .rbx), 3⟩ := rfl

theorem decode_488b5178 :
    decode [0x48,0x8b,0x51,0x78] = some ⟨.mov .q (.reg .rdx) (.mem {base := some .rcx, disp := 120}), 4⟩ := rfl

theorem decode_4c39e2 :
    decode [0x4c,0x39,0xe2] = some ⟨.bin .cmp .q (.reg .rdx) (.reg .r12), 3⟩ := rfl

theorem decode_490f42d4 :
    decode [0x49,0x0f,0x42,0xd4] = some ⟨.cmov .b .q .rdx (.reg .r12), 4⟩ := rfl

theorem decode_48895178 :
    decode [0x48,0x89,0x51,0x78] = some ⟨.mov .q (.mem {base := some .rcx, disp := 120}) (.reg .rdx), 4⟩ := rfl

theorem decode_415c :
    decode [0x41,0x5c] = some ⟨.pop .q (.reg .r12), 2⟩ := rfl

theorem decode_5d :
    decode [0x5d] = some ⟨.pop .q (.reg .rbp), 1⟩ := rfl

theorem decode_5b :
    decode [0x5b] = some ⟨.pop .q (.reg .rbx), 1⟩ := rfl

theorem decode_c3 :
    decode [0xc3] = some ⟨.ret, 1⟩ := rfl

end Quic.OnMaxStreamData.X86_64
