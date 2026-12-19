import Expected.QuicOnLossTimerX86Program
namespace Quic.OnLossTimer.X86_64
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

theorem decode_4883ec48 :
    decode [0x48,0x83,0xec,0x48] = some ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩ := rfl

theorem decode_4989ff :
    decode [0x49,0x89,0xff] = some ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩ := rfl

theorem decode_488b1e :
    decode [0x48,0x8b,0x1e] = some ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩ := rfl

theorem decode_4c01fb :
    decode [0x4c,0x01,0xfb] = some ⟨.bin .add .q (.reg .rbx) (.reg .r15), 3⟩ := rfl

theorem decode_4983ccff :
    decode [0x49,0x83,0xcc,0xff] = some ⟨.bin .or .q (.reg .r12) (.imm (-1)), 4⟩ := rfl

theorem decode_31ed :
    decode [0x31,0xed] = some ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩ := rfl

theorem decode_48896c2430 :
    decode [0x48,0x89,0x6c,0x24,0x30] = some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rbp), 5⟩ := rfl

theorem decode_488d7c2430 :
    decode [0x48,0x8d,0x7c,0x24,0x30] = some ⟨.lea .q .rdi {base := some .rsp, disp := 48}, 5⟩ := rfl

theorem decode_488d742438 :
    decode [0x48,0x8d,0x74,0x24,0x38] = some ⟨.lea .q .rsi {base := some .rsp, disp := 56}, 5⟩ := rfl

theorem decode_e83fe8ffff :
    decode [0xe8,0x3f,0xe8,0xff,0xff] = some ⟨.call (.rel (-6081)), 5⟩ := rfl

theorem decode_488b442438 :
    decode [0x48,0x8b,0x44,0x24,0x38] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩ := rfl

theorem decode_488d0403 :
    decode [0x48,0x8d,0x04,0x03] = some ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩ := rfl

theorem decode_488b4838 :
    decode [0x48,0x8b,0x48,0x38] = some ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 56}), 4⟩ := rfl

theorem decode_4c39e1 :
    decode [0x4c,0x39,0xe1] = some ⟨.bin .cmp .q (.reg .rcx) (.reg .r12), 3⟩ := rfl

theorem decode_7306 :
    decode [0x73,0x06] = some ⟨.jcc .ae 6, 2⟩ := rfl

theorem decode_4989cc :
    decode [0x49,0x89,0xcc] = some ⟨.mov .q (.reg .r12) (.reg .rcx), 3⟩ := rfl

theorem decode_4989ed :
    decode [0x49,0x89,0xed] = some ⟨.mov .q (.reg .r13) (.reg .rbp), 3⟩ := rfl

theorem decode_48ffc5 :
    decode [0x48,0xff,0xc5] = some ⟨.un .inc .q (.reg .rbp), 3⟩ := rfl

theorem decode_4883fd03 :
    decode [0x48,0x83,0xfd,0x03] = some ⟨.bin .cmp .q (.reg .rbp) (.imm 3), 4⟩ := rfl

theorem decode_72cb :
    decode [0x72,0xcb] = some ⟨.jcc .b (-53), 2⟩ := rfl

theorem decode_4983fcff :
    decode [0x49,0x83,0xfc,0xff] = some ⟨.bin .cmp .q (.reg .r12) (.imm (-1)), 4⟩ := rfl

theorem decode_7447 :
    decode [0x74,0x47] = some ⟨.jcc .e 71, 2⟩ := rfl

theorem decode_4889d8 :
    decode [0x48,0x89,0xd8] = some ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩ := rfl

theorem decode_4c29f8 :
    decode [0x4c,0x29,0xf8] = some ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩ := rfl

theorem decode_4889442420 :
    decode [0x48,0x89,0x44,0x24,0x20] = some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ := rfl

theorem decode_4c896c2428 :
    decode [0x4c,0x89,0x6c,0x24,0x28] = some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .r13), 5⟩ := rfl

theorem decode_4c89ff :
    decode [0x4c,0x89,0xff] = some ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩ := rfl

theorem decode_488d742420 :
    decode [0x48,0x8d,0x74,0x24,0x20] = some ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ := rfl

theorem decode_e84bfaffff :
    decode [0xe8,0x4b,0xfa,0xff,0xff] = some ⟨.call (.rel (-1461)), 5⟩ := rfl

theorem decode_488dbb98080000 :
    decode [0x48,0x8d,0xbb,0x98,0x08,0x00,0x00] = some ⟨.lea .q .rdi {base := some .rbx, disp := 2200}, 7⟩ := rfl

theorem decode_488bb390080000 :
    decode [0x48,0x8b,0xb3,0x90,0x08,0x00,0x00] = some ⟨.mov .q (.reg .rsi) (.mem {base := some .rbx, disp := 2192}), 7⟩ := rfl

theorem decode_4c01fe :
    decode [0x4c,0x01,0xfe] = some ⟨.bin .add .q (.reg .rsi) (.reg .r15), 3⟩ := rfl

theorem decode_e8f5f1ffff :
    decode [0xe8,0xf5,0xf1,0xff,0xff] = some ⟨.call (.rel (-3595)), 5⟩ := rfl

theorem decode_4889df :
    decode [0x48,0x89,0xdf] = some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ := rfl

theorem decode_498db7d0000000 :
    decode [0x49,0x8d,0xb7,0xd0,0x00,0x00,0x00] = some ⟨.lea .q .rsi {base := some .r15, disp := 208}, 7⟩ := rfl

theorem decode_e8a6fdffff :
    decode [0xe8,0xa6,0xfd,0xff,0xff] = some ⟨.call (.rel (-602)), 5⟩ := rfl

theorem decode_e961010000 :
    decode [0xe9,0x61,0x01,0x00,0x00] = some ⟨.jmp (.rel 353), 5⟩ := rfl

theorem decode_49c7c5ffffffff :
    decode [0x49,0xc7,0xc5,0xff,0xff,0xff,0xff] = some ⟨.mov .q (.reg .r13) (.imm (-1)), 7⟩ := rfl

theorem decode_4889ee :
    decode [0x48,0x89,0xee] = some ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩ := rfl

theorem decode_4889742430 :
    decode [0x48,0x89,0x74,0x24,0x30] = some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rsi), 5⟩ := rfl

theorem decode_e8b1e7ffff :
    decode [0xe8,0xb1,0xe7,0xff,0xff] = some ⟨.call (.rel (-6223)), 5⟩ := rfl

theorem decode_48890424 :
    decode [0x48,0x89,0x04,0x24] = some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩ := rfl

theorem decode_4883b8e801000000 :
    decode [0x48,0x83,0xb8,0xe8,0x01,0x00,0x00,0x00] = some ⟨.bin .cmp .q (.mem {base := some .rax, disp := 488}) (.imm 0), 8⟩ := rfl

theorem decode_745f :
    decode [0x74,0x5f] = some ⟨.jcc .e 95, 2⟩ := rfl

theorem decode_4883fd02 :
    decode [0x48,0x83,0xfd,0x02] = some ⟨.bin .cmp .q (.reg .rbp) (.imm 2), 4⟩ := rfl

theorem decode_750a :
    decode [0x75,0x0a] = some ⟨.jcc .ne 10, 2⟩ := rfl

theorem decode_48f7434808000000 :
    decode [0x48,0xf7,0x43,0x48,0x08,0x00,0x00,0x00] = some ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 8), 8⟩ := rfl

theorem decode_744f :
    decode [0x74,0x4f] = some ⟨.jcc .e 79, 2⟩ := rfl

theorem decode_4889742420 :
    decode [0x48,0x89,0x74,0x24,0x20] = some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩ := rfl

theorem decode_488d542428 :
    decode [0x48,0x8d,0x54,0x24,0x28] = some ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩ := rfl

theorem decode_e8b0e8ffff :
    decode [0xe8,0xb0,0xe8,0xff,0xff] = some ⟨.call (.rel (-5968)), 5⟩ := rfl

theorem decode_4885c0 :
    decode [0x48,0x85,0xc0] = some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ := rfl

theorem decode_7507 :
    decode [0x75,0x07] = some ⟨.jcc .ne 7, 2⟩ := rfl

theorem decode_488b442428 :
    decode [0x48,0x8b,0x44,0x24,0x28] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ := rfl

theorem decode_eb07 :
    decode [0xeb,0x07] = some ⟨.jmp (.rel 7), 2⟩ := rfl

theorem decode_48c7c0ffffffff :
    decode [0x48,0xc7,0xc0,0xff,0xff,0xff,0xff] = some ⟨.mov .q (.reg .rax) (.imm (-1)), 7⟩ := rfl

theorem decode_488b0c24 :
    decode [0x48,0x8b,0x0c,0x24] = some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩ := rfl

theorem decode_48034140 :
    decode [0x48,0x03,0x41,0x40] = some ⟨.bin .add .q (.reg .rax) (.mem {base := some .rcx, disp := 64}), 4⟩ := rfl

theorem decode_7206 :
    decode [0x72,0x06] = some ⟨.jcc .b 6, 2⟩ := rfl

theorem decode_4883f8ff :
    decode [0x48,0x83,0xf8,0xff] = some ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩ := rfl

theorem decode_48c7c0feffffff :
    decode [0x48,0xc7,0xc0,0xfe,0xff,0xff,0xff] = some ⟨.mov .q (.reg .rax) (.imm (-2)), 7⟩ := rfl

theorem decode_4c39e0 :
    decode [0x4c,0x39,0xe0] = some ⟨.bin .cmp .q (.reg .rax) (.reg .r12), 3⟩ := rfl

theorem decode_4989c4 :
    decode [0x49,0x89,0xc4] = some ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩ := rfl

theorem decode_0f8266ffffff :
    decode [0x0f,0x82,0x66,0xff,0xff,0xff] = some ⟨.jcc .b (-154), 6⟩ := rfl

theorem decode_4983fdff :
    decode [0x49,0x83,0xfd,0xff] = some ⟨.bin .cmp .q (.reg .r13) (.imm (-1)), 4⟩ := rfl

theorem decode_753b :
    decode [0x75,0x3b] = some ⟨.jcc .ne 59, 2⟩ := rfl

theorem decode_41bd00000000 :
    decode [0x41,0xbd,0x00,0x00,0x00,0x00] = some ⟨.mov .d (.reg .r13) (.imm 0), 6⟩ := rfl

theorem decode_be01000000 :
    decode [0xbe,0x01,0x00,0x00,0x00] = some ⟨.mov .d (.reg .rsi) (.imm 1), 5⟩ := rfl

theorem decode_e809e7ffff :
    decode [0xe8,0x09,0xe7,0xff,0xff] = some ⟨.call (.rel (-6391)), 5⟩ := rfl

theorem decode_488b08 :
    decode [0x48,0x8b,0x08] = some ⟨.mov .q (.reg .rcx) (.mem {base := some .rax}), 3⟩ := rfl

theorem decode_f6c102 :
    decode [0xf6,0xc1,0x02] = some ⟨.bin .test .b (.reg .rcx) (.imm 2), 3⟩ := rfl

theorem decode_740b :
    decode [0x74,0x0b] = some ⟨.jcc .e 11, 2⟩ := rfl

theorem decode_f6c104 :
    decode [0xf6,0xc1,0x04] = some ⟨.bin .test .b (.reg .rcx) (.imm 4), 3⟩ := rfl

theorem decode_7506 :
    decode [0x75,0x06] = some ⟨.jcc .ne 6, 2⟩ := rfl

theorem decode_41bd01000000 :
    decode [0x41,0xbd,0x01,0x00,0x00,0x00] = some ⟨.mov .d (.reg .r13) (.imm 1), 6⟩ := rfl

theorem decode_4c896c2430 :
    decode [0x4c,0x89,0x6c,0x24,0x30] = some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .r13), 5⟩ := rfl

theorem decode_e8d9e6ffff :
    decode [0xe8,0xd9,0xe6,0xff,0xff] = some ⟨.call (.rel (-6439)), 5⟩ := rfl

theorem decode_48830808 :
    decode [0x48,0x83,0x08,0x08] = some ⟨.bin .or .q (.mem {base := some .rax}) (.imm 8), 4⟩ := rfl

theorem decode_4983fd02 :
    decode [0x49,0x83,0xfd,0x02] = some ⟨.bin .cmp .q (.reg .r13) (.imm 2), 4⟩ := rfl

theorem decode_7432 :
    decode [0x74,0x32] = some ⟨.jcc .e 50, 2⟩ := rfl

theorem decode_488d542430 :
    decode [0x48,0x8d,0x54,0x24,0x30] = some ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ := rfl

theorem decode_e840000000 :
    decode [0xe8,0x40,0x00,0x00,0x00] = some ⟨.call (.rel 64), 5⟩ := rfl

theorem decode_488b442430 :
    decode [0x48,0x8b,0x44,0x24,0x30] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 48}), 5⟩ := rfl

theorem decode_48898180010000 :
    decode [0x48,0x89,0x81,0x80,0x01,0x00,0x00] = some ⟨.mov .q (.mem {base := some .rcx, disp := 384}) (.reg .rax), 7⟩ := rfl

theorem decode_4883bbf8080000ff :
    decode [0x48,0x83,0xbb,0xf8,0x08,0x00,0x00,0xff] = some ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 2296}) (.imm (-1)), 8⟩ := rfl

theorem decode_7407 :
    decode [0x74,0x07] = some ⟨.jcc .e 7, 2⟩ := rfl

theorem decode_48ff83f8080000 :
    decode [0x48,0xff,0x83,0xf8,0x08,0x00,0x00] = some ⟨.un .inc .q (.mem {base := some .rbx, disp := 2296}), 7⟩ := rfl

theorem decode_e840fcffff :
    decode [0xe8,0x40,0xfc,0xff,0xff] = some ⟨.call (.rel (-960)), 5⟩ := rfl

theorem decode_4883c448 :
    decode [0x48,0x83,0xc4,0x48] = some ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩ := rfl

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

end Quic.OnLossTimer.X86_64
