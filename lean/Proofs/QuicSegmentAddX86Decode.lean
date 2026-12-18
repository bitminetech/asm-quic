import Expected.QuicSegmentAddX86Program
namespace Quic.SegmentAdd.X86_64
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

theorem decode_4889cb :
    decode [0x48,0x89,0xcb] = some ⟨.mov .q (.reg .rbx) (.reg .rcx), 3⟩ := rfl

theorem decode_488b2e :
    decode [0x48,0x8b,0x2e] = some ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi}), 3⟩ := rfl

theorem decode_4c8b6608 :
    decode [0x4c,0x8b,0x66,0x08] = some ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 8}), 4⟩ := rfl

theorem decode_4c8b7610 :
    decode [0x4c,0x8b,0x76,0x10] = some ⟨.mov .q (.reg .r14) (.mem {base := some .rsi, disp := 16}), 4⟩ := rfl

theorem decode_4c8b6e18 :
    decode [0x4c,0x8b,0x6e,0x18] = some ⟨.mov .q (.reg .r13) (.mem {base := some .rsi, disp := 24}), 4⟩ := rfl

theorem decode_4901d5 :
    decode [0x49,0x01,0xd5] = some ⟨.bin .add .q (.reg .r13) (.reg .rdx), 3⟩ := rfl

theorem decode_4c01fd :
    decode [0x4c,0x01,0xfd] = some ⟨.bin .add .q (.reg .rbp) (.reg .r15), 3⟩ := rfl

theorem decode_4881c530010000 :
    decode [0x48,0x81,0xc5,0x30,0x01,0x00,0x00] = some ⟨.bin .add .q (.reg .rbp) (.imm 304), 7⟩ := rfl

theorem decode_4d39f4 :
    decode [0x4d,0x39,0xf4] = some ⟨.bin .cmp .q (.reg .r12) (.reg .r14), 3⟩ := rfl

theorem decode_0f83c5000000 :
    decode [0x0f,0x83,0xc5,0x00,0x00,0x00] = some ⟨.jcc .ae 197, 6⟩ := rfl

theorem decode_488b4d00 :
    decode [0x48,0x8b,0x4d,0x00] = some ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp}), 4⟩ := rfl

theorem decode_48894c2410 :
    decode [0x48,0x89,0x4c,0x24,0x10] = some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rcx), 5⟩ := rfl

theorem decode_4885c9 :
    decode [0x48,0x85,0xc9] = some ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩ := rfl

theorem decode_7433 :
    decode [0x74,0x33] = some ⟨.jcc .e 51, 2⟩ := rfl

theorem decode_498d040f :
    decode [0x49,0x8d,0x04,0x0f] = some ⟨.lea .q .rax {base := some .r15, index := some .rcx}, 4⟩ := rfl

theorem decode_488b5008 :
    decode [0x48,0x8b,0x50,0x08] = some ⟨.mov .q (.reg .rdx) (.mem {base := some .rax, disp := 8}), 4⟩ := rfl

theorem decode_4c8b4010 :
    decode [0x4c,0x8b,0x40,0x10] = some ⟨.mov .q (.reg .r8) (.mem {base := some .rax, disp := 16}), 4⟩ := rfl

theorem decode_4901d0 :
    decode [0x49,0x01,0xd0] = some ⟨.bin .add .q (.reg .r8) (.reg .rdx), 3⟩ := rfl

theorem decode_4d39c4 :
    decode [0x4d,0x39,0xc4] = some ⟨.bin .cmp .q (.reg .r12) (.reg .r8), 3⟩ := rfl

theorem decode_731a :
    decode [0x73,0x1a] = some ⟨.jcc .ae 26, 2⟩ := rfl

theorem decode_4939d4 :
    decode [0x49,0x39,0xd4] = some ⟨.bin .cmp .q (.reg .r12) (.reg .rdx), 3⟩ := rfl

theorem decode_721d :
    decode [0x72,0x1d] = some ⟨.jcc .b 29, 2⟩ := rfl

theorem decode_4d39f0 :
    decode [0x4d,0x39,0xf0] = some ⟨.bin .cmp .q (.reg .r8) (.reg .r14), 3⟩ := rfl

theorem decode_0f8395000000 :
    decode [0x0f,0x83,0x95,0x00,0x00,0x00] = some ⟨.jcc .ae 149, 6⟩ := rfl

theorem decode_4c89c1 :
    decode [0x4c,0x89,0xc1] = some ⟨.mov .q (.reg .rcx) (.reg .r8), 3⟩ := rfl

theorem decode_4c29e1 :
    decode [0x4c,0x29,0xe1] = some ⟨.bin .sub .q (.reg .rcx) (.reg .r12), 3⟩ := rfl

theorem decode_4901cd :
    decode [0x49,0x01,0xcd] = some ⟨.bin .add .q (.reg .r13) (.reg .rcx), 3⟩ := rfl

theorem decode_4d89c4 :
    decode [0x4d,0x89,0xc4] = some ⟨.mov .q (.reg .r12) (.reg .r8), 3⟩ := rfl

theorem decode_4889c5 :
    decode [0x48,0x89,0xc5] = some ⟨.mov .q (.reg .rbp) (.reg .rax), 3⟩ := rfl

theorem decode_ebb6 :
    decode [0xeb,0xb6] = some ⟨.jmp (.rel (-74)), 2⟩ := rfl

theorem decode_4c89f2 :
    decode [0x4c,0x89,0xf2] = some ⟨.mov .q (.reg .rdx) (.reg .r14), 3⟩ := rfl

theorem decode_4c39f2 :
    decode [0x4c,0x39,0xf2] = some ⟨.bin .cmp .q (.reg .rdx) (.reg .r14), 3⟩ := rfl

theorem decode_490f47d6 :
    decode [0x49,0x0f,0x47,0xd6] = some ⟨.cmov .a .q .rdx (.reg .r14), 4⟩ := rfl

theorem decode_4889542418 :
    decode [0x48,0x89,0x54,0x24,0x18] = some ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rdx), 5⟩ := rfl

theorem decode_4c29e2 :
    decode [0x4c,0x29,0xe2] = some ⟨.bin .sub .q (.reg .rdx) (.reg .r12), 3⟩ := rfl

theorem decode_488d7a18 :
    decode [0x48,0x8d,0x7a,0x18] = some ⟨.lea .q .rdi {base := some .rdx, disp := 24}, 4⟩ := rfl

theorem decode_48897c2420 :
    decode [0x48,0x89,0x7c,0x24,0x20] = some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩ := rfl

theorem decode_4c89ff :
    decode [0x4c,0x89,0xff] = some ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩ := rfl

theorem decode_488d742420 :
    decode [0x48,0x8d,0x74,0x24,0x20] = some ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ := rfl

theorem decode_488d542428 :
    decode [0x48,0x8d,0x54,0x24,0x28] = some ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩ := rfl

theorem decode_e8493bffff :
    decode [0xe8,0x49,0x3b,0xff,0xff] = some ⟨.call (.rel (-50359)), 5⟩ := rfl

theorem decode_488b442428 :
    decode [0x48,0x8b,0x44,0x24,0x28] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ := rfl

theorem decode_4885c0 :
    decode [0x48,0x85,0xc0] = some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ := rfl

theorem decode_7446 :
    decode [0x74,0x46] = some ⟨.jcc .e 70, 2⟩ := rfl

theorem decode_498d0c07 :
    decode [0x49,0x8d,0x0c,0x07] = some ⟨.lea .q .rcx {base := some .r15, index := some .rax}, 4⟩ := rfl

theorem decode_488b542410 :
    decode [0x48,0x8b,0x54,0x24,0x10] = some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩ := rfl

theorem decode_488911 :
    decode [0x48,0x89,0x11] = some ⟨.mov .q (.mem {base := some .rcx}) (.reg .rdx), 3⟩ := rfl

theorem decode_4c896108 :
    decode [0x4c,0x89,0x61,0x08] = some ⟨.mov .q (.mem {base := some .rcx, disp := 8}) (.reg .r12), 4⟩ := rfl

theorem decode_488b542418 :
    decode [0x48,0x8b,0x54,0x24,0x18] = some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 24}), 5⟩ := rfl

theorem decode_48895110 :
    decode [0x48,0x89,0x51,0x10] = some ⟨.mov .q (.mem {base := some .rcx, disp := 16}) (.reg .rdx), 4⟩ := rfl

theorem decode_48894500 :
    decode [0x48,0x89,0x45,0x00] = some ⟨.mov .q (.mem {base := some .rbp}) (.reg .rax), 4⟩ := rfl

theorem decode_4889cd :
    decode [0x48,0x89,0xcd] = some ⟨.mov .q (.reg .rbp) (.reg .rcx), 3⟩ := rfl

theorem decode_4883c118 :
    decode [0x48,0x83,0xc1,0x18] = some ⟨.bin .add .q (.reg .rcx) (.imm 24), 4⟩ := rfl

theorem decode_490fb64500 :
    decode [0x49,0x0f,0xb6,0x45,0x00] = some ⟨.movx .zero .q .b .rax (.mem {base := some .r13}), 5⟩ := rfl

theorem decode_8801 :
    decode [0x88,0x01] = some ⟨.mov .b (.mem {base := some .rcx}) (.reg .rax), 2⟩ := rfl

theorem decode_4983c501 :
    decode [0x49,0x83,0xc5,0x01] = some ⟨.bin .add .q (.reg .r13) (.imm 1), 4⟩ := rfl

theorem decode_4883c101 :
    decode [0x48,0x83,0xc1,0x01] = some ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩ := rfl

theorem decode_4883ea01 :
    decode [0x48,0x83,0xea,0x01] = some ⟨.bin .sub .q (.reg .rdx) (.imm 1), 4⟩ := rfl

theorem decode_75eb :
    decode [0x75,0xeb] = some ⟨.jcc .ne (-21), 2⟩ := rfl

theorem decode_4c8b642418 :
    decode [0x4c,0x8b,0x64,0x24,0x18] = some ⟨.mov .q (.reg .r12) (.mem {base := some .rsp, disp := 24}), 5⟩ := rfl

theorem decode_e939ffffff :
    decode [0xe9,0x39,0xff,0xff,0xff] = some ⟨.jmp (.rel (-199)), 5⟩ := rfl

theorem decode_b801000000 :
    decode [0xb8,0x01,0x00,0x00,0x00] = some ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ := rfl

theorem decode_eb02 :
    decode [0xeb,0x02] = some ⟨.jmp (.rel 2), 2⟩ := rfl

theorem decode_31c0 :
    decode [0x31,0xc0] = some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl

theorem decode_488903 :
    decode [0x48,0x89,0x03] = some ⟨.mov .q (.mem {base := some .rbx}) (.reg .rax), 3⟩ := rfl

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

end Quic.SegmentAdd.X86_64
