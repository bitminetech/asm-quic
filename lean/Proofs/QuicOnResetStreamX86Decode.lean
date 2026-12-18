import Expected.QuicOnResetStreamX86Program
namespace Quic.OnResetStream.X86_64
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

theorem decode_4989f4 :
    decode [0x49,0x89,0xf4] = some ⟨.mov .q (.reg .r12) (.reg .rsi), 3⟩ := rfl

theorem decode_e8aefbffff :
    decode [0xe8,0xae,0xfb,0xff,0xff] = some ⟨.call (.rel (-1106)), 5⟩ := rfl

theorem decode_488b7d08 :
    decode [0x48,0x8b,0x7d,0x08] = some ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 8}), 4⟩ := rfl

theorem decode_4885ff :
    decode [0x48,0x85,0xff] = some ⟨.bin .test .q (.reg .rdi) (.reg .rdi), 3⟩ := rfl

theorem decode_747a :
    decode [0x74,0x7a] = some ⟨.jcc .e 122, 2⟩ := rfl

theorem decode_4801df :
    decode [0x48,0x01,0xdf] = some ⟨.bin .add .q (.reg .rdi) (.reg .rbx), 3⟩ := rfl

theorem decode_48f7473000010000 :
    decode [0x48,0xf7,0x47,0x30,0x00,0x01,0x00,0x00] = some ⟨.bin .test .q (.mem {base := some .rdi, disp := 48}) (.imm 256), 8⟩ := rfl

theorem decode_756d :
    decode [0x75,0x6d] = some ⟨.jcc .ne 109, 2⟩ := rfl

theorem decode_498b3424 :
    decode [0x49,0x8b,0x34,0x24] = some ⟨.mov .q (.reg .rsi) (.mem {base := some .r12}), 4⟩ := rfl

theorem decode_4801de :
    decode [0x48,0x01,0xde] = some ⟨.bin .add .q (.reg .rsi) (.reg .rbx), 3⟩ := rfl

theorem decode_498d542418 :
    decode [0x49,0x8d,0x54,0x24,0x18] = some ⟨.lea .q .rdx {base := some .r12, disp := 24}, 5⟩ := rfl

theorem decode_4889e9 :
    decode [0x48,0x89,0xe9] = some ⟨.mov .q (.reg .rcx) (.reg .rbp), 3⟩ := rfl

theorem decode_e8b4fcffff :
    decode [0xe8,0xb4,0xfc,0xff,0xff] = some ⟨.call (.rel (-844)), 5⟩ := rfl

theorem decode_48837d0000 :
    decode [0x48,0x83,0x7d,0x00,0x00] = some ⟨.bin .cmp .q (.mem {base := some .rbp}) (.imm 0), 5⟩ := rfl

theorem decode_7552 :
    decode [0x75,0x52] = some ⟨.jcc .ne 82, 2⟩ := rfl

theorem decode_498b4c2410 :
    decode [0x49,0x8b,0x4c,0x24,0x10] = some ⟨.mov .q (.reg .rcx) (.mem {base := some .r12, disp := 16}), 5⟩ := rfl

theorem decode_48894f38 :
    decode [0x48,0x89,0x4f,0x38] = some ⟨.mov .q (.mem {base := some .rdi, disp := 56}) (.reg .rcx), 4⟩ := rfl

theorem decode_498b442418 :
    decode [0x49,0x8b,0x44,0x24,0x18] = some ⟨.mov .q (.reg .rax) (.mem {base := some .r12, disp := 24}), 5⟩ := rfl

theorem decode_4889c1 :
    decode [0x48,0x89,0xc1] = some ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩ := rfl

theorem decode_482b8f38010000 :
    decode [0x48,0x2b,0x8f,0x38,0x01,0x00,0x00] = some ⟨.bin .sub .q (.reg .rcx) (.mem {base := some .rdi, disp := 312}), 7⟩ := rfl

theorem decode_48018e60080000 :
    decode [0x48,0x01,0x8e,0x60,0x08,0x00,0x00] = some ⟨.bin .add .q (.mem {base := some .rsi, disp := 2144}) (.reg .rcx), 7⟩ := rfl

theorem decode_48898738010000 :
    decode [0x48,0x89,0x87,0x38,0x01,0x00,0x00] = some ⟨.mov .q (.mem {base := some .rdi, disp := 312}) (.reg .rax), 7⟩ := rfl

theorem decode_488b4730 :
    decode [0x48,0x8b,0x47,0x30] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 48}), 4⟩ := rfl

theorem decode_480d08010000 :
    decode [0x48,0x0d,0x08,0x01,0x00,0x00] = some ⟨.bin .or .q (.reg .rax) (.imm 264), 6⟩ := rfl

theorem decode_4883e0fb :
    decode [0x48,0x83,0xe0,0xfb] = some ⟨.bin .and .q (.reg .rax) (.imm (-5)), 4⟩ := rfl

theorem decode_48894730 :
    decode [0x48,0x89,0x47,0x30] = some ⟨.mov .q (.mem {base := some .rdi, disp := 48}) (.reg .rax), 4⟩ := rfl

theorem decode_4889df :
    decode [0x48,0x89,0xdf] = some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ := rfl

theorem decode_488d7508 :
    decode [0x48,0x8d,0x75,0x08] = some ⟨.lea .q .rsi {base := some .rbp, disp := 8}, 4⟩ := rfl

theorem decode_e81bf7ffff :
    decode [0xe8,0x1b,0xf7,0xff,0xff] = some ⟨.call (.rel (-2277)), 5⟩ := rfl

theorem decode_415c :
    decode [0x41,0x5c] = some ⟨.pop .q (.reg .r12), 2⟩ := rfl

theorem decode_5d :
    decode [0x5d] = some ⟨.pop .q (.reg .rbp), 1⟩ := rfl

theorem decode_5b :
    decode [0x5b] = some ⟨.pop .q (.reg .rbx), 1⟩ := rfl

theorem decode_c3 :
    decode [0xc3] = some ⟨.ret, 1⟩ := rfl

end Quic.OnResetStream.X86_64
