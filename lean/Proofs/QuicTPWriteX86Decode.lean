import Expected.QuicTPWriteX86Program
namespace Quic.TPWrite.X86_64
open X86

theorem decode_53 :
    decode [0x53] = some ⟨.push .q (.reg .rbx), 1⟩ := rfl

theorem decode_55 :
    decode [0x55] = some ⟨.push .q (.reg .rbp), 1⟩ := rfl

theorem decode_4154 :
    decode [0x41,0x54] = some ⟨.push .q (.reg .r12), 2⟩ := rfl

theorem decode_4155 :
    decode [0x41,0x55] = some ⟨.push .q (.reg .r13), 2⟩ := rfl

theorem decode_4883ec68 :
    decode [0x48,0x83,0xec,0x68] = some ⟨.bin .sub .q (.reg .rsp) (.imm 104), 4⟩ := rfl

theorem decode_4989fc :
    decode [0x49,0x89,0xfc] = some ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩ := rfl

theorem decode_4889f3 :
    decode [0x48,0x89,0xf3] = some ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩ := rfl

theorem decode_4989d5 :
    decode [0x49,0x89,0xd5] = some ⟨.mov .q (.reg .r13) (.reg .rdx), 3⟩ := rfl

theorem decode_488d7a08 :
    decode [0x48,0x8d,0x7a,0x08] = some ⟨.lea .q .rdi {base := some .rdx, disp := 8}, 4⟩ := rfl

theorem decode_48c744243011000000 :
    decode [0x48,0xc7,0x44,0x24,0x30,0x11,0x00,0x00,0x00] = some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 17), 9⟩ := rfl

theorem decode_be01000000 :
    decode [0xbe,0x01,0x00,0x00,0x00] = some ⟨.mov .d (.reg .rsi) (.imm 1), 5⟩ := rfl

theorem decode_498b542450 :
    decode [0x49,0x8b,0x54,0x24,0x50] = some ⟨.mov .q (.reg .rdx) (.mem {base := some .r12, disp := 80}), 5⟩ := rfl

theorem decode_48897c2438 :
    decode [0x48,0x89,0x7c,0x24,0x38] = some ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rdi), 5⟩ := rfl

theorem decode_4889742420 :
    decode [0x48,0x89,0x74,0x24,0x20] = some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩ := rfl

theorem decode_4889542428 :
    decode [0x48,0x89,0x54,0x24,0x28] = some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩ := rfl

theorem decode_488d7c2420 :
    decode [0x48,0x8d,0x7c,0x24,0x20] = some ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩ := rfl

theorem decode_488d742428 :
    decode [0x48,0x8d,0x74,0x24,0x28] = some ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩ := rfl

theorem decode_488d542430 :
    decode [0x48,0x8d,0x54,0x24,0x30] = some ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ := rfl

theorem decode_488d4c2440 :
    decode [0x48,0x8d,0x4c,0x24,0x40] = some ⟨.lea .q .rcx {base := some .rsp, disp := 64}, 5⟩ := rfl

theorem decode_e86efeffff :
    decode [0xe8,0x6e,0xfe,0xff,0xff] = some ⟨.call (.rel (-402)), 5⟩ := rfl

theorem decode_85c0 :
    decode [0x85,0xc0] = some ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ := rfl

theorem decode_7402 :
    decode [0x74,0x02] = some ⟨.jcc .e 2, 2⟩ := rfl

theorem decode_0f0b :
    decode [0x0f,0x0b] = some ⟨.ud2, 2⟩ := rfl

theorem decode_488b7c2438 :
    decode [0x48,0x8b,0x7c,0x24,0x38] = some ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 56}), 5⟩ := rfl

theorem decode_488d742448 :
    decode [0x48,0x8d,0x74,0x24,0x48] = some ⟨.lea .q .rsi {base := some .rsp, disp := 72}, 5⟩ := rfl

theorem decode_488b542440 :
    decode [0x48,0x8b,0x54,0x24,0x40] = some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩ := rfl

theorem decode_4889d1 :
    decode [0x48,0x89,0xd1] = some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ := rfl

theorem decode_f3a4 :
    decode [0xf3,0xa4] = some ⟨.repstrop .rep .movs .b, 2⟩ := rfl

theorem decode_4889f8 :
    decode [0x48,0x89,0xf8] = some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ := rfl

theorem decode_4889c7 :
    decode [0x48,0x89,0xc7] = some ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩ := rfl

theorem decode_be03000000 :
    decode [0xbe,0x03,0x00,0x00,0x00] = some ⟨.mov .d (.reg .rsi) (.imm 3), 5⟩ := rfl

theorem decode_baac050000 :
    decode [0xba,0xac,0x05,0x00,0x00] = some ⟨.mov .d (.reg .rdx) (.imm 1452), 5⟩ := rfl

theorem decode_e81cfeffff :
    decode [0xe8,0x1c,0xfe,0xff,0xff] = some ⟨.call (.rel (-484)), 5⟩ := rfl

theorem decode_be04000000 :
    decode [0xbe,0x04,0x00,0x00,0x00] = some ⟨.mov .d (.reg .rsi) (.imm 4), 5⟩ := rfl

theorem decode_498b542468 :
    decode [0x49,0x8b,0x54,0x24,0x68] = some ⟨.mov .q (.reg .rdx) (.mem {base := some .r12, disp := 104}), 5⟩ := rfl

theorem decode_e8cafdffff :
    decode [0xe8,0xca,0xfd,0xff,0xff] = some ⟨.call (.rel (-566)), 5⟩ := rfl

theorem decode_be05000000 :
    decode [0xbe,0x05,0x00,0x00,0x00] = some ⟨.mov .d (.reg .rsi) (.imm 5), 5⟩ := rfl

theorem decode_498b542470 :
    decode [0x49,0x8b,0x54,0x24,0x70] = some ⟨.mov .q (.reg .rdx) (.mem {base := some .r12, disp := 112}), 5⟩ := rfl

theorem decode_e878fdffff :
    decode [0xe8,0x78,0xfd,0xff,0xff] = some ⟨.call (.rel (-648)), 5⟩ := rfl

theorem decode_be06000000 :
    decode [0xbe,0x06,0x00,0x00,0x00] = some ⟨.mov .d (.reg .rsi) (.imm 6), 5⟩ := rfl

theorem decode_e826fdffff :
    decode [0xe8,0x26,0xfd,0xff,0xff] = some ⟨.call (.rel (-730)), 5⟩ := rfl

theorem decode_be08000000 :
    decode [0xbe,0x08,0x00,0x00,0x00] = some ⟨.mov .d (.reg .rsi) (.imm 8), 5⟩ := rfl

theorem decode_498b542478 :
    decode [0x49,0x8b,0x54,0x24,0x78] = some ⟨.mov .q (.reg .rdx) (.mem {base := some .r12, disp := 120}), 5⟩ := rfl

theorem decode_e8d4fcffff :
    decode [0xe8,0xd4,0xfc,0xff,0xff] = some ⟨.call (.rel (-812)), 5⟩ := rfl

theorem decode_c6000c :
    decode [0xc6,0x00,0x0c] = some ⟨.mov .b (.mem {base := some .rax}) (.imm 12), 3⟩ := rfl

theorem decode_c6400100 :
    decode [0xc6,0x40,0x01,0x00] = some ⟨.mov .b (.mem {base := some .rax, disp := 1}) (.imm 0), 4⟩ := rfl

theorem decode_c640020f :
    decode [0xc6,0x40,0x02,0x0f] = some ⟨.mov .b (.mem {base := some .rax, disp := 2}) (.imm 15), 4⟩ := rfl

theorem decode_c6400308 :
    decode [0xc6,0x40,0x03,0x08] = some ⟨.mov .b (.mem {base := some .rax, disp := 3}) (.imm 8), 4⟩ := rfl

theorem decode_488d7804 :
    decode [0x48,0x8d,0x78,0x04] = some ⟨.lea .q .rdi {base := some .rax, disp := 4}, 4⟩ := rfl

theorem decode_488d7360 :
    decode [0x48,0x8d,0x73,0x60] = some ⟨.lea .q .rsi {base := some .rbx, disp := 96}, 4⟩ := rfl

theorem decode_ba08000000 :
    decode [0xba,0x08,0x00,0x00,0x00] = some ⟨.mov .d (.reg .rdx) (.imm 8), 5⟩ := rfl

theorem decode_48837b1000 :
    decode [0x48,0x83,0x7b,0x10,0x00] = some ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩ := rfl

theorem decode_7420 :
    decode [0x74,0x20] = some ⟨.jcc .e 32, 2⟩ := rfl

theorem decode_c60000 :
    decode [0xc6,0x00,0x00] = some ⟨.mov .b (.mem {base := some .rax}) (.imm 0), 3⟩ := rfl

theorem decode_488b93e8000000 :
    decode [0x48,0x8b,0x93,0xe8,0x00,0x00,0x00] = some ⟨.mov .q (.reg .rdx) (.mem {base := some .rbx, disp := 232}), 7⟩ := rfl

theorem decode_885001 :
    decode [0x88,0x50,0x01] = some ⟨.mov .b (.mem {base := some .rax, disp := 1}) (.reg .rdx), 3⟩ := rfl

theorem decode_488d7802 :
    decode [0x48,0x8d,0x78,0x02] = some ⟨.lea .q .rdi {base := some .rax, disp := 2}, 4⟩ := rfl

theorem decode_488db3f0000000 :
    decode [0x48,0x8d,0xb3,0xf0,0x00,0x00,0x00] = some ⟨.lea .q .rsi {base := some .rbx, disp := 240}, 7⟩ := rfl

theorem decode_4c29e8 :
    decode [0x4c,0x29,0xe8] = some ⟨.bin .sub .q (.reg .rax) (.reg .r13), 3⟩ := rfl

theorem decode_4883e808 :
    decode [0x48,0x83,0xe8,0x08] = some ⟨.bin .sub .q (.reg .rax) (.imm 8), 4⟩ := rfl

theorem decode_49894500 :
    decode [0x49,0x89,0x45,0x00] = some ⟨.mov .q (.mem {base := some .r13}) (.reg .rax), 4⟩ := rfl

theorem decode_31c0 :
    decode [0x31,0xc0] = some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl

theorem decode_4883c468 :
    decode [0x48,0x83,0xc4,0x68] = some ⟨.bin .add .q (.reg .rsp) (.imm 104), 4⟩ := rfl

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

end Quic.TPWrite.X86_64
