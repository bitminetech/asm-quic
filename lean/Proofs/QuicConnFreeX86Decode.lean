import Expected.QuicConnFreeX86Engine
namespace Quic.ConnFree.X86_64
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

theorem decode_488bbbf0070000 :
    decode [0x48,0x8b,0xbb,0xf0,0x07,0x00,0x00] = some ⟨.mov .q (.reg .rdi) (.mem {base := some .rbx, disp := 2032}), 7⟩ := rfl

theorem decode_48897c2430 :
    decode [0x48,0x89,0x7c,0x24,0x30] = some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩ := rfl

theorem decode_488d742430 :
    decode [0x48,0x8d,0x74,0x24,0x30] = some ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩ := rfl

theorem decode_4c89ff :
    decode [0x4c,0x89,0xff] = some ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩ := rfl

theorem decode_e8e065ffff :
    decode [0xe8,0xe0,0x65,0xff,0xff] = some ⟨.call (.rel (-39456)), 5⟩ := rfl

theorem decode_4c8bab90080000 :
    decode [0x4c,0x8b,0xab,0x90,0x08,0x00,0x00] = some ⟨.mov .q (.reg .r13) (.mem {base := some .rbx, disp := 2192}), 7⟩ := rfl

theorem decode_4d85ed :
    decode [0x4d,0x85,0xed] = some ⟨.bin .test .q (.reg .r13) (.reg .r13), 3⟩ := rfl

theorem decode_743e :
    decode [0x74,0x3e] = some ⟨.jcc .e 62, 2⟩ := rfl

theorem decode_488b8398080000 :
    decode [0x48,0x8b,0x83,0x98,0x08,0x00,0x00] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 2200}), 7⟩ := rfl

theorem decode_48c1e007 :
    decode [0x48,0xc1,0xe0,0x07] = some ⟨.shift .shl .q (.reg .rax) (.imm8 7), 4⟩ := rfl

theorem decode_4c01e8 :
    decode [0x4c,0x01,0xe8] = some ⟨.bin .add .q (.reg .rax) (.reg .r13), 3⟩ := rfl

theorem decode_498b3c07 :
    decode [0x49,0x8b,0x3c,0x07] = some ⟨.mov .q (.reg .rdi) (.mem {base := some .r15, index := some .rax}), 4⟩ := rfl

theorem decode_4885ff :
    decode [0x48,0x85,0xff] = some ⟨.bin .test .q (.reg .rdi) (.reg .rdi), 3⟩ := rfl

theorem decode_7412 :
    decode [0x74,0x12] = some ⟨.jcc .e 18, 2⟩ := rfl

theorem decode_e8ab65ffff :
    decode [0xe8,0xab,0x65,0xff,0xff] = some ⟨.call (.rel (-39509)), 5⟩ := rfl

theorem decode_4c89ef :
    decode [0x4c,0x89,0xef] = some ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩ := rfl

theorem decode_e89665ffff :
    decode [0xe8,0x96,0x65,0xff,0xff] = some ⟨.call (.rel (-39530)), 5⟩ := rfl

theorem decode_488bbb48010000 :
    decode [0x48,0x8b,0xbb,0x48,0x01,0x00,0x00] = some ⟨.mov .q (.reg .rdi) (.mem {base := some .rbx, disp := 328}), 7⟩ := rfl

theorem decode_e87d65ffff :
    decode [0xe8,0x7d,0x65,0xff,0xff] = some ⟨.call (.rel (-39555)), 5⟩ := rfl

theorem decode_488dab58010000 :
    decode [0x48,0x8d,0xab,0x58,0x01,0x00,0x00] = some ⟨.lea .q .rbp {base := some .rbx, disp := 344}, 7⟩ := rfl

theorem decode_41bc03000000 :
    decode [0x41,0xbc,0x03,0x00,0x00,0x00] = some ⟨.mov .d (.reg .r12) (.imm 3), 6⟩ := rfl

theorem decode_488bbd70010000 :
    decode [0x48,0x8b,0xbd,0x70,0x01,0x00,0x00] = some ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 368}), 7⟩ := rfl

theorem decode_e85765ffff :
    decode [0xe8,0x57,0x65,0xff,0xff] = some ⟨.call (.rel (-39593)), 5⟩ := rfl

theorem decode_488bbd88010000 :
    decode [0x48,0x8b,0xbd,0x88,0x01,0x00,0x00] = some ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 392}), 7⟩ := rfl

theorem decode_e83e65ffff :
    decode [0xe8,0x3e,0x65,0xff,0xff] = some ⟨.call (.rel (-39618)), 5⟩ := rfl

theorem decode_48c7857001000000000000 :
    decode [0x48,0xc7,0x85,0x70,0x01,0x00,0x00,0x00,0x00,0x00,0x00] = some ⟨.mov .q (.mem {base := some .rbp, disp := 368}) (.imm 0), 11⟩ := rfl

theorem decode_48c7858801000000000000 :
    decode [0x48,0xc7,0x85,0x88,0x01,0x00,0x00,0x00,0x00,0x00,0x00] = some ⟨.mov .q (.mem {base := some .rbp, disp := 392}) (.imm 0), 11⟩ := rfl

theorem decode_4881c5f0010000 :
    decode [0x48,0x81,0xc5,0xf0,0x01,0x00,0x00] = some ⟨.bin .add .q (.reg .rbp) (.imm 496), 7⟩ := rfl

theorem decode_49ffcc :
    decode [0x49,0xff,0xcc] = some ⟨.un .dec .q (.reg .r12), 3⟩ := rfl

theorem decode_75ac :
    decode [0x75,0xac] = some ⟨.jcc .ne (-84), 2⟩ := rfl

theorem decode_4c8ba388080000 :
    decode [0x4c,0x8b,0xa3,0x88,0x08,0x00,0x00] = some ⟨.mov .q (.reg .r12) (.mem {base := some .rbx, disp := 2184}), 7⟩ := rfl

theorem decode_4983fcff :
    decode [0x49,0x83,0xfc,0xff] = some ⟨.bin .cmp .q (.reg .r12) (.imm (-1)), 4⟩ := rfl

theorem decode_7437 :
    decode [0x74,0x37] = some ⟨.jcc .e 55, 2⟩ := rfl

theorem decode_4c89642420 :
    decode [0x4c,0x89,0x64,0x24,0x20] = some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .r12), 5⟩ := rfl

theorem decode_498dbfa0030000 :
    decode [0x49,0x8d,0xbf,0xa0,0x03,0x00,0x00] = some ⟨.lea .q .rdi {base := some .r15, disp := 928}, 7⟩ := rfl

theorem decode_488d742420 :
    decode [0x48,0x8d,0x74,0x24,0x20] = some ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ := rfl

theorem decode_488d542428 :
    decode [0x48,0x8d,0x54,0x24,0x28] = some ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩ := rfl

theorem decode_e8946affff :
    decode [0xe8,0x94,0x6a,0xff,0xff] = some ⟨.call (.rel (-38252)), 5⟩ := rfl

theorem decode_488b442428 :
    decode [0x48,0x8b,0x44,0x24,0x28] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ := rfl

theorem decode_498d0407 :
    decode [0x49,0x8d,0x04,0x07] = some ⟨.lea .q .rax {base := some .r15, index := some .rax}, 4⟩ := rfl

theorem decode_4c8b6018 :
    decode [0x4c,0x8b,0x60,0x18] = some ⟨.mov .q (.reg .r12) (.mem {base := some .rax, disp := 24}), 4⟩ := rfl

theorem decode_488d742428 :
    decode [0x48,0x8d,0x74,0x24,0x28] = some ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩ := rfl

theorem decode_e8fa1b0000 :
    decode [0xe8,0xfa,0x1b,0x00,0x00] = some ⟨.call (.rel 7162), 5⟩ := rfl

theorem decode_ebc3 :
    decode [0xeb,0xc3] = some ⟨.jmp (.rel (-61)), 2⟩ := rfl

theorem decode_31c0 :
    decode [0x31,0xc0] = some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl

theorem decode_488983f0070000 :
    decode [0x48,0x89,0x83,0xf0,0x07,0x00,0x00] = some ⟨.mov .q (.mem {base := some .rbx, disp := 2032}) (.reg .rax), 7⟩ := rfl

theorem decode_48898390080000 :
    decode [0x48,0x89,0x83,0x90,0x08,0x00,0x00] = some ⟨.mov .q (.mem {base := some .rbx, disp := 2192}) (.reg .rax), 7⟩ := rfl

theorem decode_48898348010000 :
    decode [0x48,0x89,0x83,0x48,0x01,0x00,0x00] = some ⟨.mov .q (.mem {base := some .rbx, disp := 328}) (.reg .rax), 7⟩ := rfl

theorem decode_894304 :
    decode [0x89,0x43,0x04] = some ⟨.mov .d (.mem {base := some .rbx, disp := 4}) (.reg .rax), 3⟩ := rfl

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

end Quic.ConnFree.X86_64
