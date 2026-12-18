import Expected.QuicOnStreamWriteX86Program
namespace Quic.OnStreamWrite.X86_64
open X86

theorem decode_53 :
    decode [0x53] = some ⟨.push .q (.reg .rbx), 1⟩ := rfl

theorem decode_55 :
    decode [0x55] = some ⟨.push .q (.reg .rbp), 1⟩ := rfl

theorem decode_4154 :
    decode [0x41,0x54] = some ⟨.push .q (.reg .r12), 2⟩ := rfl

theorem decode_4155 :
    decode [0x41,0x55] = some ⟨.push .q (.reg .r13), 2⟩ := rfl

theorem decode_4883ec28 :
    decode [0x48,0x83,0xec,0x28] = some ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩ := rfl

theorem decode_4989f5 :
    decode [0x49,0x89,0xf5] = some ⟨.mov .q (.reg .r13) (.reg .rsi), 3⟩ := rfl

theorem decode_48893c24 :
    decode [0x48,0x89,0x3c,0x24] = some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩ := rfl

theorem decode_488d7710 :
    decode [0x48,0x8d,0x77,0x10] = some ⟨.lea .q .rsi {base := some .rdi, disp := 16}, 4⟩ := rfl

theorem decode_4c89ef :
    decode [0x4c,0x89,0xef] = some ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩ := rfl

theorem decode_488d542408 :
    decode [0x48,0x8d,0x54,0x24,0x08] = some ⟨.lea .q .rdx {base := some .rsp, disp := 8}, 5⟩ := rfl

theorem decode_e8de49ffff :
    decode [0xe8,0xde,0x49,0xff,0xff] = some ⟨.call (.rel (-46626)), 5⟩ := rfl

theorem decode_488b442408 :
    decode [0x48,0x8b,0x44,0x24,0x08] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩ := rfl

theorem decode_4885c0 :
    decode [0x48,0x85,0xc0] = some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ := rfl

theorem decode_0f84e5000000 :
    decode [0x0f,0x84,0xe5,0x00,0x00,0x00] = some ⟨.jcc .e 229, 6⟩ := rfl

theorem decode_498d6c0500 :
    decode [0x49,0x8d,0x6c,0x05,0x00] = some ⟨.lea .q .rbp {base := some .r13, index := some .rax}, 5⟩ := rfl

theorem decode_48f7453010080000 :
    decode [0x48,0xf7,0x45,0x30,0x10,0x08,0x00,0x00] = some ⟨.bin .test .q (.mem {base := some .rbp, disp := 48}) (.imm 2064), 8⟩ := rfl

theorem decode_0f85d2000000 :
    decode [0x0f,0x85,0xd2,0x00,0x00,0x00] = some ⟨.jcc .ne 210, 6⟩ := rfl

theorem decode_488b0c24 :
    decode [0x48,0x8b,0x0c,0x24] = some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩ := rfl

theorem decode_488b4118 :
    decode [0x48,0x8b,0x41,0x18] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := 24}), 4⟩ := rfl

theorem decode_4889c3 :
    decode [0x48,0x89,0xc3] = some ⟨.mov .q (.reg .rbx) (.reg .rax), 3⟩ := rfl

theorem decode_0f84be000000 :
    decode [0x0f,0x84,0xbe,0x00,0x00,0x00] = some ⟨.jcc .e 190, 6⟩ := rfl

theorem decode_488b4d60 :
    decode [0x48,0x8b,0x4d,0x60] = some ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 96}), 4⟩ := rfl

theorem decode_48baffffffffffffff3f :
    decode [0x48,0xba,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0x3f] = some ⟨.mov .q (.reg .rdx) (.imm 4611686018427387903), 10⟩ := rfl

theorem decode_4829ca :
    decode [0x48,0x29,0xca] = some ⟨.bin .sub .q (.reg .rdx) (.reg .rcx), 3⟩ := rfl

theorem decode_4839d0 :
    decode [0x48,0x39,0xd0] = some ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩ := rfl

theorem decode_0f878c000000 :
    decode [0x0f,0x87,0x8c,0x00,0x00,0x00] = some ⟨.jcc .a 140, 6⟩ := rfl

theorem decode_482b4d58 :
    decode [0x48,0x2b,0x4d,0x58] = some ⟨.bin .sub .q (.reg .rcx) (.mem {base := some .rbp, disp := 88}), 4⟩ := rfl

theorem decode_4801c1 :
    decode [0x48,0x01,0xc1] = some ⟨.bin .add .q (.reg .rcx) (.reg .rax), 3⟩ := rfl

theorem decode_498b9590000000 :
    decode [0x49,0x8b,0x95,0x90,0x00,0x00,0x00] = some ⟨.mov .q (.reg .rdx) (.mem {base := some .r13, disp := 144}), 7⟩ := rfl

theorem decode_4839d1 :
    decode [0x48,0x39,0xd1] = some ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩ := rfl

theorem decode_7779 :
    decode [0x77,0x79] = some ⟨.jcc .a 121, 2⟩ := rfl

theorem decode_488d7810 :
    decode [0x48,0x8d,0x78,0x10] = some ⟨.lea .q .rdi {base := some .rax, disp := 16}, 4⟩ := rfl

theorem decode_48897c2410 :
    decode [0x48,0x89,0x7c,0x24,0x10] = some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdi), 5⟩ := rfl

theorem decode_488d742410 :
    decode [0x48,0x8d,0x74,0x24,0x10] = some ⟨.lea .q .rsi {base := some .rsp, disp := 16}, 5⟩ := rfl

theorem decode_488d542418 :
    decode [0x48,0x8d,0x54,0x24,0x18] = some ⟨.lea .q .rdx {base := some .rsp, disp := 24}, 5⟩ := rfl

theorem decode_e8b144ffff :
    decode [0xe8,0xb1,0x44,0xff,0xff] = some ⟨.call (.rel (-47951)), 5⟩ := rfl

theorem decode_488b442418 :
    decode [0x48,0x8b,0x44,0x24,0x18] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩ := rfl

theorem decode_7454 :
    decode [0x74,0x54] = some ⟨.jcc .e 84, 2⟩ := rfl

theorem decode_4989c4 :
    decode [0x49,0x89,0xc4] = some ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩ := rfl

theorem decode_4b8d442500 :
    decode [0x4b,0x8d,0x44,0x25,0x00] = some ⟨.lea .q .rax {base := some .r13, index := some .r12}, 5⟩ := rfl

theorem decode_48c70000000000 :
    decode [0x48,0xc7,0x00,0x00,0x00,0x00,0x00] = some ⟨.mov .q (.mem {base := some .rax}) (.imm 0), 7⟩ := rfl

theorem decode_48895808 :
    decode [0x48,0x89,0x58,0x08] = some ⟨.mov .q (.mem {base := some .rax, disp := 8}) (.reg .rbx), 4⟩ := rfl

theorem decode_488b3424 :
    decode [0x48,0x8b,0x34,0x24] = some ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp}), 4⟩ := rfl

theorem decode_4883c620 :
    decode [0x48,0x83,0xc6,0x20] = some ⟨.bin .add .q (.reg .rsi) (.imm 32), 4⟩ := rfl

theorem decode_48895c2410 :
    decode [0x48,0x89,0x5c,0x24,0x10] = some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rbx), 5⟩ := rfl

theorem decode_488d542410 :
    decode [0x48,0x8d,0x54,0x24,0x10] = some ⟨.lea .q .rdx {base := some .rsp, disp := 16}, 5⟩ := rfl

theorem decode_e80944ffff :
    decode [0xe8,0x09,0x44,0xff,0xff] = some ⟨.call (.rel (-48119)), 5⟩ := rfl

theorem decode_488b4550 :
    decode [0x48,0x8b,0x45,0x50] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 80}), 4⟩ := rfl

theorem decode_7407 :
    decode [0x74,0x07] = some ⟨.jcc .e 7, 2⟩ := rfl

theorem decode_4d89640500 :
    decode [0x4d,0x89,0x64,0x05,0x00] = some ⟨.mov .q (.mem {base := some .r13, index := some .rax}) (.reg .r12), 5⟩ := rfl

theorem decode_eb0c :
    decode [0xeb,0x0c] = some ⟨.jmp (.rel 12), 2⟩ := rfl

theorem decode_4c896548 :
    decode [0x4c,0x89,0x65,0x48] = some ⟨.mov .q (.mem {base := some .rbp, disp := 72}) (.reg .r12), 4⟩ := rfl

theorem decode_488b4560 :
    decode [0x48,0x8b,0x45,0x60] = some ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 96}), 4⟩ := rfl

theorem decode_48894558 :
    decode [0x48,0x89,0x45,0x58] = some ⟨.mov .q (.mem {base := some .rbp, disp := 88}) (.reg .rax), 4⟩ := rfl

theorem decode_4c896550 :
    decode [0x4c,0x89,0x65,0x50] = some ⟨.mov .q (.mem {base := some .rbp, disp := 80}) (.reg .r12), 4⟩ := rfl

theorem decode_48015d60 :
    decode [0x48,0x01,0x5d,0x60] = some ⟨.bin .add .q (.mem {base := some .rbp, disp := 96}) (.reg .rbx), 4⟩ := rfl

theorem decode_eb18 :
    decode [0xeb,0x18] = some ⟨.jmp (.rel 24), 2⟩ := rfl

theorem decode_48c7042400000000 :
    decode [0x48,0xc7,0x04,0x24,0x00,0x00,0x00,0x00] = some ⟨.mov .q (.mem {base := some .rsp}) (.imm 0), 8⟩ := rfl

theorem decode_488d742408 :
    decode [0x48,0x8d,0x74,0x24,0x08] = some ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩ := rfl

theorem decode_4889e2 :
    decode [0x48,0x89,0xe2] = some ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩ := rfl

theorem decode_e89b000000 :
    decode [0xe8,0x9b,0x00,0x00,0x00] = some ⟨.call (.rel 155), 5⟩ := rfl

theorem decode_31c0 :
    decode [0x31,0xc0] = some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := rfl

theorem decode_4883c428 :
    decode [0x48,0x83,0xc4,0x28] = some ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ := rfl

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

end Quic.OnStreamWrite.X86_64
