import Expected.QuicFrameStreamX86Program
namespace Quic.FrameStream.X86_64
open X86

theorem decode_53 :
    decode [0x53] = some ⟨.push .q (.reg .rbx), 1⟩ := rfl

theorem decode_55 :
    decode [0x55] = some ⟨.push .q (.reg .rbp), 1⟩ := rfl

theorem decode_4154 :
    decode [0x41,0x54] = some ⟨.push .q (.reg .r12), 2⟩ := rfl

theorem decode_4155 :
    decode [0x41,0x55] = some ⟨.push .q (.reg .r13), 2⟩ := rfl

theorem decode_4883ec58 :
    decode [0x48,0x83,0xec,0x58] = some ⟨.bin .sub .q (.reg .rsp) (.imm 88), 4⟩ := rfl

theorem decode_4889fb :
    decode [0x48,0x89,0xfb] = some ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ := rfl

theorem decode_4889d5 :
    decode [0x48,0x89,0xd5] = some ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩ := rfl

theorem decode_4989cc :
    decode [0x49,0x89,0xcc] = some ⟨.mov .q (.reg .r12) (.reg .rcx), 3⟩ := rfl

theorem decode_488b06 :
    decode [0x48,0x8b,0x06] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ := rfl

theorem decode_4c8b5608 :
    decode [0x4c,0x8b,0x56,0x08] = some ⟨.mov .q (.reg .r10) (.mem {base := some .rsi, disp := 8}), 4⟩ := rfl

theorem decode_4c8b6e18 :
    decode [0x4c,0x8b,0x6e,0x18] = some ⟨.mov .q (.reg .r13) (.mem {base := some .rsi, disp := 24}), 4⟩ := rfl

theorem decode_488b7610 :
    decode [0x48,0x8b,0x76,0x10] = some ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi, disp := 16}), 4⟩ := rfl

theorem decode_4889442420 :
    decode [0x48,0x89,0x44,0x24,0x20] = some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ := rfl

theorem decode_4889ef :
    decode [0x48,0x89,0xef] = some ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ := rfl

theorem decode_488d542428 :
    decode [0x48,0x8d,0x54,0x24,0x28] = some ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩ := rfl

theorem decode_41bb08000000 :
    decode [0x41,0xbb,0x08,0x00,0x00,0x00] = some ⟨.mov .d (.reg .r11) (.imm 8), 6⟩ := rfl

theorem decode_4531c9 :
    decode [0x45,0x31,0xc9] = some ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩ := rfl

theorem decode_4d85dd :
    decode [0x4d,0x85,0xdd] = some ⟨.bin .test .q (.reg .r13) (.reg .r11), 3⟩ := rfl

theorem decode_744c :
    decode [0x74,0x4c] = some ⟨.jcc .e 76, 2⟩ := rfl

theorem decode_4939f2 :
    decode [0x49,0x39,0xf2] = some ⟨.bin .cmp .q (.reg .r10) (.reg .rsi), 3⟩ := rfl

theorem decode_0f83ac000000 :
    decode [0x0f,0x83,0xac,0x00,0x00,0x00] = some ⟨.jcc .ae 172, 6⟩ := rfl

theorem decode_420fb60c17 :
    decode [0x42,0x0f,0xb6,0x0c,0x17] = some ⟨.movx .zero .d .b .rcx (.mem {base := some .rdi, index := some .r10}), 5⟩ := rfl

theorem decode_4189c9 :
    decode [0x41,0x89,0xc9] = some ⟨.mov .d (.reg .r9) (.reg .rcx), 3⟩ := rfl

theorem decode_c1e906 :
    decode [0xc1,0xe9,0x06] = some ⟨.shift .shr .d (.reg .rcx) (.imm8 6), 3⟩ := rfl

theorem decode_41b801000000 :
    decode [0x41,0xb8,0x01,0x00,0x00,0x00] = some ⟨.mov .d (.reg .r8) (.imm 1), 6⟩ := rfl

theorem decode_49d3e0 :
    decode [0x49,0xd3,0xe0] = some ⟨.shift .shl .q (.reg .r8) .cl, 3⟩ := rfl

theorem decode_4889f0 :
    decode [0x48,0x89,0xf0] = some ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩ := rfl

theorem decode_4c29d0 :
    decode [0x4c,0x29,0xd0] = some ⟨.bin .sub .q (.reg .rax) (.reg .r10), 3⟩ := rfl

theorem decode_4c39c0 :
    decode [0x4c,0x39,0xc0] = some ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩ := rfl

theorem decode_0f8289000000 :
    decode [0x0f,0x82,0x89,0x00,0x00,0x00] = some ⟨.jcc .b 137, 6⟩ := rfl

theorem decode_4d01d0 :
    decode [0x4d,0x01,0xd0] = some ⟨.bin .add .q (.reg .r8) (.reg .r10), 3⟩ := rfl

theorem decode_4183e13f :
    decode [0x41,0x83,0xe1,0x3f] = some ⟨.bin .and .d (.reg .r9) (.imm 63), 4⟩ := rfl

theorem decode_49ffc2 :
    decode [0x49,0xff,0xc2] = some ⟨.un .inc .q (.reg .r10), 3⟩ := rfl

theorem decode_4d39c2 :
    decode [0x4d,0x39,0xc2] = some ⟨.bin .cmp .q (.reg .r10) (.reg .r8), 3⟩ := rfl

theorem decode_7311 :
    decode [0x73,0x11] = some ⟨.jcc .ae 17, 2⟩ := rfl

theorem decode_49c1e108 :
    decode [0x49,0xc1,0xe1,0x08] = some ⟨.shift .shl .q (.reg .r9) (.imm8 8), 4⟩ := rfl

theorem decode_4909c9 :
    decode [0x49,0x09,0xc9] = some ⟨.bin .or .q (.reg .r9) (.reg .rcx), 3⟩ := rfl

theorem decode_ebea :
    decode [0xeb,0xea] = some ⟨.jmp (.rel (-22)), 2⟩ := rfl

theorem decode_4c890a :
    decode [0x4c,0x89,0x0a] = some ⟨.mov .q (.mem {base := some .rdx}) (.reg .r9), 3⟩ := rfl

theorem decode_4883c208 :
    decode [0x48,0x83,0xc2,0x08] = some ⟨.bin .add .q (.reg .rdx) (.imm 8), 4⟩ := rfl

theorem decode_49d1eb :
    decode [0x49,0xd1,0xeb] = some ⟨.shift .shr .q (.reg .r11) (.imm8 1), 3⟩ := rfl

theorem decode_4983fb01 :
    decode [0x49,0x83,0xfb,0x01] = some ⟨.bin .cmp .q (.reg .r11) (.imm 1), 4⟩ := rfl

theorem decode_759c :
    decode [0x75,0x9c] = some ⟨.jcc .ne (-100), 2⟩ := rfl

theorem decode_4c29d6 :
    decode [0x4c,0x29,0xd6] = some ⟨.bin .sub .q (.reg .rsi) (.reg .r10), 3⟩ := rfl

theorem decode_488b442438 :
    decode [0x48,0x8b,0x44,0x24,0x38] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩ := rfl

theorem decode_4839f0 :
    decode [0x48,0x39,0xf0] = some ⟨.bin .cmp .q (.reg .rax) (.reg .rsi), 3⟩ := rfl

theorem decode_774c :
    decode [0x77,0x4c] = some ⟨.jcc .a 76, 2⟩ := rfl

theorem decode_41f6c502 :
    decode [0x41,0xf6,0xc5,0x02] = some ⟨.bin .test .b (.reg .r13) (.imm 2), 4⟩ := rfl

theorem decode_480f44c6 :
    decode [0x48,0x0f,0x44,0xc6] = some ⟨.cmov .e .q .rax (.reg .rsi), 4⟩ := rfl

theorem decode_4889442438 :
    decode [0x48,0x89,0x44,0x24,0x38] = some ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rax), 5⟩ := rfl

theorem decode_4c01d0 :
    decode [0x4c,0x01,0xd0] = some ⟨.bin .add .q (.reg .rax) (.reg .r10), 3⟩ := rfl

theorem decode_48890424 :
    decode [0x48,0x89,0x04,0x24] = some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩ := rfl

theorem decode_4c89d0 :
    decode [0x4c,0x89,0xd0] = some ⟨.mov .q (.reg .rax) (.reg .r10), 3⟩ := rfl

theorem decode_83e007 :
    decode [0x83,0xe0,0x07] = some ⟨.bin .and .d (.reg .rax) (.imm 7), 3⟩ := rfl

theorem decode_4183e501 :
    decode [0x41,0x83,0xe5,0x01] = some ⟨.bin .and .d (.reg .r13) (.imm 1), 4⟩ := rfl

theorem decode_4889442440 :
    decode [0x48,0x89,0x44,0x24,0x40] = some ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rax), 5⟩ := rfl

theorem decode_4c896c2448 :
    decode [0x4c,0x89,0x6c,0x24,0x48] = some ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .r13), 5⟩ := rfl

theorem decode_4983e2f8 :
    decode [0x49,0x83,0xe2,0xf8] = some ⟨.bin .and .q (.reg .r10) (.imm (-8)), 4⟩ := rfl

theorem decode_4889df :
    decode [0x48,0x89,0xdf] = some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ := rfl

theorem decode_488d742420 :
    decode [0x48,0x8d,0x74,0x24,0x20] = some ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ := rfl

theorem decode_4a8d541500 :
    decode [0x4a,0x8d,0x54,0x15,0x00] = some ⟨.lea .q .rdx {base := some .rbp, index := some .r10}, 5⟩ := rfl

theorem decode_4c89e1 :
    decode [0x4c,0x89,0xe1] = some ⟨.mov .q (.reg .rcx) (.reg .r12), 3⟩ := rfl

theorem decode_e839d3ffff :
    decode [0xe8,0x39,0xd3,0xff,0xff] = some ⟨.call (.rel (-11463)), 5⟩ := rfl

theorem decode_488b0c24 :
    decode [0x48,0x8b,0x0c,0x24] = some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩ := rfl

theorem decode_49894c2408 :
    decode [0x49,0x89,0x4c,0x24,0x08] = some ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .rcx), 5⟩ := rfl

theorem decode_eb05 :
    decode [0xeb,0x05] = some ⟨.jmp (.rel 5), 2⟩ := rfl

theorem decode_b802000000 :
    decode [0xb8,0x02,0x00,0x00,0x00] = some ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ := rfl

theorem decode_4883c458 :
    decode [0x48,0x83,0xc4,0x58] = some ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩ := rfl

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

end Quic.FrameStream.X86_64
