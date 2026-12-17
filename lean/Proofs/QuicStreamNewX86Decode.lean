import Expected.QuicStreamNewX86Program
namespace Quic.StreamNew.X86_64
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

theorem decode_4883ec38 :
    decode [0x48,0x83,0xec,0x38] = some ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩ := rfl

theorem decode_4989ff :
    decode [0x49,0x89,0xff] = some ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩ := rfl

theorem decode_4889f5 :
    decode [0x48,0x89,0xf5] = some ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ := rfl

theorem decode_488b1e :
    decode [0x48,0x8b,0x1e] = some ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩ := rfl

theorem decode_4903bfa0030000 :
    decode [0x49,0x03,0xbf,0xa0,0x03,0x00,0x00] = some ⟨.bin .add .q (.reg .rdi) (.mem {base := some .r15, disp := 928}), 7⟩ := rfl

theorem decode_4989fd :
    decode [0x49,0x89,0xfd] = some ⟨.mov .q (.reg .r13) (.reg .rdi), 3⟩ := rfl

theorem decode_498db7a8030000 :
    decode [0x49,0x8d,0xb7,0xa8,0x03,0x00,0x00] = some ⟨.lea .q .rsi {base := some .r15, disp := 936}, 7⟩ := rfl

theorem decode_48c744242060010000 :
    decode [0x48,0xc7,0x44,0x24,0x20,0x60,0x01,0x00,0x00] = some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 352), 9⟩ := rfl

theorem decode_488d542420 :
    decode [0x48,0x8d,0x54,0x24,0x20] = some ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ := rfl

theorem decode_488d4c2428 :
    decode [0x48,0x8d,0x4c,0x24,0x28] = some ⟨.lea .q .rcx {base := some .rsp, disp := 40}, 5⟩ := rfl

theorem decode_e8004effff :
    decode [0xe8,0x00,0x4e,0xff,0xff] = some ⟨.call (.rel (-45568)), 5⟩ := rfl

theorem decode_85c0 :
    decode [0x85,0xc0] = some ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ := rfl

theorem decode_0f85b7000000 :
    decode [0x0f,0x85,0xb7,0x00,0x00,0x00] = some ⟨.jcc .ne 183, 6⟩ := rfl

theorem decode_4c01fb :
    decode [0x4c,0x01,0xfb] = some ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩ := rfl

theorem decode_4c036c2428 :
    decode [0x4c,0x03,0x6c,0x24,0x28] = some ⟨.bin .add .q (.reg .r13) (.mem {base := some .rsp, disp := 40}), 5⟩ := rfl

theorem decode_4889d8 :
    decode [0x48,0x89,0xd8] = some ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩ := rfl

theorem decode_4c29f8 :
    decode [0x4c,0x29,0xf8] = some ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩ := rfl

theorem decode_4889442420 :
    decode [0x48,0x89,0x44,0x24,0x20] = some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ := rfl

theorem decode_498dbf90030000 :
    decode [0x49,0x8d,0xbf,0x90,0x03,0x00,0x00] = some ⟨.lea .q .rdi {base := some .r15, disp := 912}, 7⟩ := rfl

theorem decode_488d742420 :
    decode [0x48,0x8d,0x74,0x24,0x20] = some ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ := rfl

theorem decode_488d542428 :
    decode [0x48,0x8d,0x54,0x24,0x28] = some ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩ := rfl

theorem decode_e8df4effff :
    decode [0xe8,0xdf,0x4e,0xff,0xff] = some ⟨.call (.rel (-45345)), 5⟩ := rfl

theorem decode_488b442428 :
    decode [0x48,0x8b,0x44,0x24,0x28] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ := rfl

theorem decode_49894508 :
    decode [0x49,0x89,0x45,0x08] = some ⟨.mov .q (.mem {base := some .r13, disp := 8}) (.reg .rax), 4⟩ := rfl

theorem decode_8b03 :
    decode [0x8b,0x03] = some ⟨.mov .d (.reg .rax) (.mem {base := some .rbx}), 2⟩ := rfl

theorem decode_49894510 :
    decode [0x49,0x89,0x45,0x10] = some ⟨.mov .q (.mem {base := some .r13, disp := 16}) (.reg .rax), 4⟩ := rfl

theorem decode_488b5508 :
    decode [0x48,0x8b,0x55,0x08] = some ⟨.mov .q (.reg .rdx) (.mem {base := some .rbp, disp := 8}), 4⟩ := rfl

theorem decode_49895520 :
    decode [0x49,0x89,0x55,0x20] = some ⟨.mov .q (.mem {base := some .r13, disp := 32}) (.reg .rdx), 4⟩ := rfl

theorem decode_488b4510 :
    decode [0x48,0x8b,0x45,0x10] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 16}), 4⟩ := rfl

theorem decode_49894528 :
    decode [0x49,0x89,0x45,0x28] = some ⟨.mov .q (.mem {base := some .r13, disp := 40}) (.reg .rax), 4⟩ := rfl

theorem decode_31c0 :
    decode [0x31,0xc0] = some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl

theorem decode_4883faff :
    decode [0x48,0x83,0xfa,0xff] = some ⟨.bin .cmp .q (.reg .rdx) (.imm (-1)), 4⟩ := rfl

theorem decode_0f94c0 :
    decode [0x0f,0x94,0xc0] = some ⟨.setcc .e (.reg .rax), 3⟩ := rfl

theorem decode_488b8cc310080000 :
    decode [0x48,0x8b,0x8c,0xc3,0x10,0x08,0x00,0x00] = some ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, index := some .rax, scale := .s8, disp := 2064}), 8⟩ := rfl

theorem decode_49894d78 :
    decode [0x49,0x89,0x4d,0x78] = some ⟨.mov .q (.mem {base := some .r13, disp := 120}) (.reg .rcx), 4⟩ := rfl

theorem decode_83c802 :
    decode [0x83,0xc8,0x02] = some ⟨.bin .or .d (.reg .rax) (.imm 2), 3⟩ := rfl

theorem decode_49894530 :
    decode [0x49,0x89,0x45,0x30] = some ⟨.mov .q (.mem {base := some .r13, disp := 48}) (.reg .rax), 4⟩ := rfl

theorem decode_49c78548010000ffffffff :
    decode [0x49,0xc7,0x85,0x48,0x01,0x00,0x00,0xff,0xff,0xff,0xff] = some ⟨.mov .q (.mem {base := some .r13, disp := 328}) (.imm (-1)), 11⟩ := rfl

theorem decode_498b8780000000 :
    decode [0x49,0x8b,0x87,0x80,0x00,0x00,0x00] = some ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 128}), 7⟩ := rfl

theorem decode_49898550010000 :
    decode [0x49,0x89,0x85,0x50,0x01,0x00,0x00] = some ⟨.mov .q (.mem {base := some .r13, disp := 336}) (.reg .rax), 7⟩ := rfl

theorem decode_488b8388080000 :
    decode [0x48,0x8b,0x83,0x88,0x08,0x00,0x00] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2184}), 7⟩ := rfl

theorem decode_49894518 :
    decode [0x49,0x89,0x45,0x18] = some ⟨.mov .q (.mem {base := some .r13, disp := 24}) (.reg .rax), 4⟩ := rfl

theorem decode_4c89e8 :
    decode [0x4c,0x89,0xe8] = some ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩ := rfl

theorem decode_498dbfa0030000 :
    decode [0x49,0x8d,0xbf,0xa0,0x03,0x00,0x00] = some ⟨.lea .q .rdi {base := some .r15, disp := 928}, 7⟩ := rfl

theorem decode_e8bf4effff :
    decode [0xe8,0xbf,0x4e,0xff,0xff] = some ⟨.call (.rel (-45377)), 5⟩ := rfl

theorem decode_48898388080000 :
    decode [0x48,0x89,0x83,0x88,0x08,0x00,0x00] = some ⟨.mov .q (.mem {base := some .rbx, disp := 2184}) (.reg .rax), 7⟩ := rfl

theorem decode_4883c438 :
    decode [0x48,0x83,0xc4,0x38] = some ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩ := rfl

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

end Quic.StreamNew.X86_64
