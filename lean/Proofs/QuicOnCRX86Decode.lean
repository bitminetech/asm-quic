import Expected.QuicOnCRX86Program
namespace Quic.OnCR.X86_64
open X86

theorem decode_53 :
    decode [0x53] = some ⟨.push .q (.reg .rbx), 1⟩ := rfl

theorem decode_55 :
    decode [0x55] = some ⟨.push .q (.reg .rbp), 1⟩ := rfl

theorem decode_4c8b4e08 :
    decode [0x4c,0x8b,0x4e,0x08] = some ⟨.mov .q (.reg .r9) (.mem {base := some .rsi, disp := 8}), 4⟩ := rfl

theorem decode_488b36 :
    decode [0x48,0x8b,0x36] = some ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩ := rfl

theorem decode_4c39ce :
    decode [0x4c,0x39,0xce] = some ⟨.bin .cmp .q (.reg .rsi) (.reg .r9), 3⟩ := rfl

theorem decode_0f83b0010000 :
    decode [0x0f,0x83,0xb0,0x01,0x00,0x00] = some ⟨.jcc .ae 432, 6⟩ := rfl

theorem decode_4c0fb61c37 :
    decode [0x4c,0x0f,0xb6,0x1c,0x37] = some ⟨.movx .zero .q .b .r11 (.mem {base := some .rdi, index := some .rsi}), 5⟩ := rfl

theorem decode_48c7c06d010000 :
    decode [0x48,0xc7,0xc0,0x6d,0x01,0x00,0x00] = some ⟨.mov .q (.reg .rax) (.imm 365), 7⟩ := rfl

theorem decode_4983fb00 :
    decode [0x49,0x83,0xfb,0x00] = some ⟨.bin .cmp .q (.reg .r11) (.imm 0), 4⟩ := rfl

theorem decode_7407 :
    decode [0x74,0x07] = some ⟨.jcc .e 7, 2⟩ := rfl

theorem decode_48c7c02f010000 :
    decode [0x48,0xc7,0xc0,0x2f,0x01,0x00,0x00] = some ⟨.mov .q (.reg .rax) (.imm 303), 7⟩ := rfl

theorem decode_4c01de :
    decode [0x4c,0x01,0xde] = some ⟨.bin .add .q (.reg .rsi) (.reg .r11), 3⟩ := rfl

theorem decode_4883c601 :
    decode [0x48,0x83,0xc6,0x01] = some ⟨.bin .add .q (.reg .rsi) (.imm 1), 4⟩ := rfl

theorem decode_4989f0 :
    decode [0x49,0x89,0xf0] = some ⟨.mov .q (.reg .r8) (.reg .rsi), 3⟩ := rfl

theorem decode_4983c002 :
    decode [0x49,0x83,0xc0,0x02] = some ⟨.bin .add .q (.reg .r8) (.imm 2), 4⟩ := rfl

theorem decode_4d39c8 :
    decode [0x4d,0x39,0xc8] = some ⟨.bin .cmp .q (.reg .r8) (.reg .r9), 3⟩ := rfl

theorem decode_0f8780010000 :
    decode [0x0f,0x87,0x80,0x01,0x00,0x00] = some ⟨.jcc .a 384, 6⟩ := rfl

theorem decode_4c0fb61437 :
    decode [0x4c,0x0f,0xb6,0x14,0x37] = some ⟨.movx .zero .q .b .r10 (.mem {base := some .rdi, index := some .rsi}), 5⟩ := rfl

theorem decode_49c1e208 :
    decode [0x49,0xc1,0xe2,0x08] = some ⟨.shift .shl .q (.reg .r10) (.imm8 8), 4⟩ := rfl

theorem decode_480fb65c3701 :
    decode [0x48,0x0f,0xb6,0x5c,0x37,0x01] = some ⟨.movx .zero .q .b .rbx (.mem {base := some .rdi, index := some .rsi, disp := 1}), 6⟩ := rfl

theorem decode_4901da :
    decode [0x49,0x01,0xda] = some ⟨.bin .add .q (.reg .r10) (.reg .rbx), 3⟩ := rfl

theorem decode_4d01c2 :
    decode [0x4d,0x01,0xc2] = some ⟨.bin .add .q (.reg .r10) (.reg .r8), 3⟩ := rfl

theorem decode_4d39ca :
    decode [0x4d,0x39,0xca] = some ⟨.bin .cmp .q (.reg .r10) (.reg .r9), 3⟩ := rfl

theorem decode_0f8762010000 :
    decode [0x0f,0x87,0x62,0x01,0x00,0x00] = some ⟨.jcc .a 354, 6⟩ := rfl

theorem decode_48c7c001000000 :
    decode [0x48,0xc7,0xc0,0x01,0x00,0x00,0x00] = some ⟨.mov .q (.reg .rax) (.imm 1), 7⟩ := rfl

theorem decode_4d89d1 :
    decode [0x4d,0x89,0xd1] = some ⟨.mov .q (.reg .r9) (.reg .r10), 3⟩ := rfl

theorem decode_4c89c6 :
    decode [0x4c,0x89,0xc6] = some ⟨.mov .q (.reg .rsi) (.reg .r8), 3⟩ := rfl

theorem decode_0f8441010000 :
    decode [0x0f,0x84,0x41,0x01,0x00,0x00] = some ⟨.jcc .e 321, 6⟩ := rfl

theorem decode_4989f2 :
    decode [0x49,0x89,0xf2] = some ⟨.mov .q (.reg .r10) (.reg .rsi), 3⟩ := rfl

theorem decode_4983c204 :
    decode [0x49,0x83,0xc2,0x04] = some ⟨.bin .add .q (.reg .r10) (.imm 4), 4⟩ := rfl

theorem decode_0f8737010000 :
    decode [0x0f,0x87,0x37,0x01,0x00,0x00] = some ⟨.jcc .a 311, 6⟩ := rfl

theorem decode_480fb60c37 :
    decode [0x48,0x0f,0xb6,0x0c,0x37] = some ⟨.movx .zero .q .b .rcx (.mem {base := some .rdi, index := some .rsi}), 5⟩ := rfl

theorem decode_48c1e108 :
    decode [0x48,0xc1,0xe1,0x08] = some ⟨.shift .shl .q (.reg .rcx) (.imm8 8), 4⟩ := rfl

theorem decode_4801d9 :
    decode [0x48,0x01,0xd9] = some ⟨.bin .add .q (.reg .rcx) (.reg .rbx), 3⟩ := rfl

theorem decode_4c0fb65c3702 :
    decode [0x4c,0x0f,0xb6,0x5c,0x37,0x02] = some ⟨.movx .zero .q .b .r11 (.mem {base := some .rdi, index := some .rsi, disp := 2}), 6⟩ := rfl

theorem decode_49c1e308 :
    decode [0x49,0xc1,0xe3,0x08] = some ⟨.shift .shl .q (.reg .r11) (.imm8 8), 4⟩ := rfl

theorem decode_480fb65c3703 :
    decode [0x48,0x0f,0xb6,0x5c,0x37,0x03] = some ⟨.movx .zero .q .b .rbx (.mem {base := some .rdi, index := some .rsi, disp := 3}), 6⟩ := rfl

theorem decode_4901db :
    decode [0x49,0x01,0xdb] = some ⟨.bin .add .q (.reg .r11) (.reg .rbx), 3⟩ := rfl

theorem decode_4d01da :
    decode [0x4d,0x01,0xda] = some ⟨.bin .add .q (.reg .r10) (.reg .r11), 3⟩ := rfl

theorem decode_0f8706010000 :
    decode [0x0f,0x87,0x06,0x01,0x00,0x00] = some ⟨.jcc .a 262, 6⟩ := rfl

theorem decode_483d2f010000 :
    decode [0x48,0x3d,0x2f,0x01,0x00,0x00] = some ⟨.bin .cmp .q (.reg .rax) (.imm 303), 6⟩ := rfl

theorem decode_0f84ec000000 :
    decode [0x0f,0x84,0xec,0x00,0x00,0x00] = some ⟨.jcc .e 236, 6⟩ := rfl

theorem decode_4c89c5 :
    decode [0x4c,0x89,0xc5] = some ⟨.mov .q (.reg .rbp) (.reg .r8), 3⟩ := rfl

theorem decode_4839f5 :
    decode [0x48,0x39,0xf5] = some ⟨.bin .cmp .q (.reg .rbp) (.reg .rsi), 3⟩ := rfl

theorem decode_7437 :
    decode [0x74,0x37] = some ⟨.jcc .e 55, 2⟩ := rfl

theorem decode_4c0fb61c2f :
    decode [0x4c,0x0f,0xb6,0x1c,0x2f] = some ⟨.movx .zero .q .b .r11 (.mem {base := some .rdi, index := some .rbp}), 5⟩ := rfl

theorem decode_480fb65c2f01 :
    decode [0x48,0x0f,0xb6,0x5c,0x2f,0x01] = some ⟨.movx .zero .q .b .rbx (.mem {base := some .rdi, index := some .rbp, disp := 1}), 6⟩ := rfl

theorem decode_4939cb :
    decode [0x49,0x39,0xcb] = some ⟨.bin .cmp .q (.reg .r11) (.reg .rcx), 3⟩ := rfl

theorem decode_0f84c2000000 :
    decode [0x0f,0x84,0xc2,0x00,0x00,0x00] = some ⟨.jcc .e 194, 6⟩ := rfl

theorem decode_4c0fb65c2f02 :
    decode [0x4c,0x0f,0xb6,0x5c,0x2f,0x02] = some ⟨.movx .zero .q .b .r11 (.mem {base := some .rdi, index := some .rbp, disp := 2}), 6⟩ := rfl

theorem decode_480fb65c2f03 :
    decode [0x48,0x0f,0xb6,0x5c,0x2f,0x03] = some ⟨.movx .zero .q .b .rbx (.mem {base := some .rdi, index := some .rbp, disp := 3}), 6⟩ := rfl

theorem decode_4c01dd :
    decode [0x4c,0x01,0xdd] = some ⟨.bin .add .q (.reg .rbp) (.reg .r11), 3⟩ := rfl

theorem decode_4883c504 :
    decode [0x48,0x83,0xc5,0x04] = some ⟨.bin .add .q (.reg .rbp) (.imm 4), 4⟩ := rfl

theorem decode_ebc4 :
    decode [0xeb,0xc4] = some ⟨.jmp (.rel (-60)), 2⟩ := rfl

theorem decode_4883f801 :
    decode [0x48,0x83,0xf8,0x01] = some ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩ := rfl

theorem decode_0f84a3000000 :
    decode [0x0f,0x84,0xa3,0x00,0x00,0x00] = some ⟨.jcc .e 163, 6⟩ := rfl

theorem decode_4883f90d :
    decode [0x48,0x83,0xf9,0x0d] = some ⟨.bin .cmp .q (.reg .rcx) (.imm 13), 4⟩ := rfl

theorem decode_7422 :
    decode [0x74,0x22] = some ⟨.jcc .e 34, 2⟩ := rfl

theorem decode_4883f939 :
    decode [0x48,0x83,0xf9,0x39] = some ⟨.bin .cmp .q (.reg .rcx) (.imm 57), 4⟩ := rfl

theorem decode_0f8793000000 :
    decode [0x0f,0x87,0x93,0x00,0x00,0x00] = some ⟨.jcc .a 147, 6⟩ := rfl

theorem decode_49bb03c43900003e0a02 :
    decode [0x49,0xbb,0x03,0xc4,0x39,0x00,0x00,0x3e,0x0a,0x02] = some ⟨.mov .q (.reg .r11) (.imm 146998107567670275), 10⟩ := rfl

theorem decode_49d3eb :
    decode [0x49,0xd3,0xeb] = some ⟨.shift .shr .q (.reg .r11) .cl, 3⟩ := rfl

theorem decode_49f7c301000000 :
    decode [0x49,0xf7,0xc3,0x01,0x00,0x00,0x00] = some ⟨.bin .test .q (.reg .r11) (.imm 1), 7⟩ := rfl

theorem decode_7576 :
    decode [0x75,0x76] = some ⟨.jcc .ne 118, 2⟩ := rfl

theorem decode_eb7b :
    decode [0xeb,0x7b] = some ⟨.jmp (.rel 123), 2⟩ := rfl

theorem decode_48c7c032010000 :
    decode [0x48,0xc7,0xc0,0x32,0x01,0x00,0x00] = some ⟨.mov .q (.reg .rax) (.imm 306), 7⟩ := rfl

theorem decode_4889f5 :
    decode [0x48,0x89,0xf5] = some ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ := rfl

theorem decode_4883c508 :
    decode [0x48,0x83,0xc5,0x08] = some ⟨.bin .add .q (.reg .rbp) (.imm 8), 4⟩ := rfl

theorem decode_4c39d5 :
    decode [0x4c,0x39,0xd5] = some ⟨.bin .cmp .q (.reg .rbp) (.reg .r10), 3⟩ := rfl

theorem decode_7768 :
    decode [0x77,0x68] = some ⟨.jcc .a 104, 2⟩ := rfl

theorem decode_4c0fb65c3704 :
    decode [0x4c,0x0f,0xb6,0x5c,0x37,0x04] = some ⟨.movx .zero .q .b .r11 (.mem {base := some .rdi, index := some .rsi, disp := 4}), 6⟩ := rfl

theorem decode_480fb65c3705 :
    decode [0x48,0x0f,0xb6,0x5c,0x37,0x05] = some ⟨.movx .zero .q .b .rbx (.mem {base := some .rdi, index := some .rsi, disp := 5}), 6⟩ := rfl

theorem decode_754c :
    decode [0x75,0x4c] = some ⟨.jcc .ne 76, 2⟩ := rfl

theorem decode_4883c506 :
    decode [0x48,0x83,0xc5,0x06] = some ⟨.bin .add .q (.reg .rbp) (.imm 6), 4⟩ := rfl

theorem decode_4901eb :
    decode [0x49,0x01,0xeb] = some ⟨.bin .add .q (.reg .r11) (.reg .rbp), 3⟩ := rfl

theorem decode_4d39d3 :
    decode [0x4d,0x39,0xd3] = some ⟨.bin .cmp .q (.reg .r11) (.reg .r10), 3⟩ := rfl

theorem decode_753d :
    decode [0x75,0x3d] = some ⟨.jcc .ne 61, 2⟩ := rfl

theorem decode_48c7c028010000 :
    decode [0x48,0xc7,0xc0,0x28,0x01,0x00,0x00] = some ⟨.mov .q (.reg .rax) (.imm 296), 7⟩ := rfl

theorem decode_4981fb03040000 :
    decode [0x49,0x81,0xfb,0x03,0x04,0x00,0x00] = some ⟨.bin .cmp .q (.reg .r11) (.imm 1027), 7⟩ := rfl

theorem decode_740b :
    decode [0x74,0x0b] = some ⟨.jcc .e 11, 2⟩ := rfl

theorem decode_4883c502 :
    decode [0x48,0x83,0xc5,0x02] = some ⟨.bin .add .q (.reg .rbp) (.imm 2), 4⟩ := rfl

theorem decode_75dc :
    decode [0x75,0xdc] = some ⟨.jcc .ne (-36), 2⟩ := rfl

theorem decode_eb10 :
    decode [0xeb,0x10] = some ⟨.jmp (.rel 16), 2⟩ := rfl

theorem decode_48c7c000000000 :
    decode [0x48,0xc7,0xc0,0x00,0x00,0x00,0x00] = some ⟨.mov .q (.reg .rax) (.imm 0), 7⟩ := rfl

theorem decode_eb07 :
    decode [0xeb,0x07] = some ⟨.jmp (.rel 7), 2⟩ := rfl

theorem decode_4c89d6 :
    decode [0x4c,0x89,0xd6] = some ⟨.mov .q (.reg .rsi) (.reg .r10), 3⟩ := rfl

theorem decode_e9b6feffff :
    decode [0xe9,0xb6,0xfe,0xff,0xff] = some ⟨.jmp (.rel (-330)), 5⟩ := rfl

theorem decode_7507 :
    decode [0x75,0x07] = some ⟨.jcc .ne 7, 2⟩ := rfl

theorem decode_488902 :
    decode [0x48,0x89,0x02] = some ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩ := rfl

theorem decode_5d :
    decode [0x5d] = some ⟨.pop .q (.reg .rbp), 1⟩ := rfl

theorem decode_5b :
    decode [0x5b] = some ⟨.pop .q (.reg .rbx), 1⟩ := rfl

theorem decode_c3 :
    decode [0xc3] = some ⟨.ret, 1⟩ := rfl

end Quic.OnCR.X86_64
