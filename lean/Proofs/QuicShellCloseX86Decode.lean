import Expected.QuicShellCloseX86Engine

namespace Quic.ShellClose.X86_64
open X86

theorem decode_53 :
    decode [0x53] = some (.ordinary ⟨.push .q (.reg .rbx), 1⟩) := rfl

theorem decode_55 :
    decode [0x55] = some (.ordinary ⟨.push .q (.reg .rbp), 1⟩) := rfl

theorem decode_4154 :
    decode [0x41,0x54] = some (.ordinary ⟨.push .q (.reg .r12), 2⟩) := rfl

theorem decode_4155 :
    decode [0x41,0x55] = some (.ordinary ⟨.push .q (.reg .r13), 2⟩) := rfl

theorem decode_4156 :
    decode [0x41,0x56] = some (.ordinary ⟨.push .q (.reg .r14), 2⟩) := rfl

theorem decode_4157 :
    decode [0x41,0x57] = some (.ordinary ⟨.push .q (.reg .r15), 2⟩) := rfl

theorem decode_4883ec08 :
    decode [0x48,0x83,0xec,0x08] = some (.ordinary ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩) := rfl

theorem decode_4989fc :
    decode [0x49,0x89,0xfc] = some (.ordinary ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩) := rfl

theorem decode_8b6f08 :
    decode [0x8b,0x6f,0x08] = some (.ordinary ⟨.mov .d (.reg .rbp) (.mem {base := some .rdi, disp := 8}), 3⟩) := rfl

theorem decode_488d5f10 :
    decode [0x48,0x8d,0x5f,0x10] = some (.ordinary ⟨.lea .q .rbx {base := some .rdi, disp := 16}, 4⟩) := rfl

theorem decode_85ed :
    decode [0x85,0xed] = some (.ordinary ⟨.bin .test .d (.reg .rbp) (.reg .rbp), 2⟩) := rfl

theorem decode_7416 :
    decode [0x74,0x16] = some (.ordinary ⟨.jcc .e 22, 2⟩) := rfl

theorem decode_488b3b :
    decode [0x48,0x8b,0x3b] = some (.ordinary ⟨.mov .q (.reg .rdi) (.mem {base := some .rbx}), 3⟩) := rfl

theorem decode_b803000000 :
    decode [0xb8,0x03,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rax) (.imm 3), 5⟩) := rfl

theorem decode_0f05 :
    decode [0x0f,0x05] = some .syscall := rfl

theorem decode_48894308 :
    decode [0x48,0x89,0x43,0x08] = some (.ordinary ⟨.mov .q (.mem {base := some .rbx, disp := 8}) (.reg .rax), 4⟩) := rfl

theorem decode_4883c328 :
    decode [0x48,0x83,0xc3,0x28] = some (.ordinary ⟨.bin .add .q (.reg .rbx) (.imm 40), 4⟩) := rfl

theorem decode_ffcd :
    decode [0xff,0xcd] = some (.ordinary ⟨.un .dec .d (.reg .rbp), 2⟩) := rfl

theorem decode_75ea :
    decode [0x75,0xea] = some (.ordinary ⟨.jcc .ne (-22), 2⟩) := rfl

theorem decode_31c0 :
    decode [0x31,0xc0] = some (.ordinary ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩) := rfl

theorem decode_4989442408 :
    decode [0x49,0x89,0x44,0x24,0x08] = some (.ordinary ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .rax), 5⟩) := rfl

theorem decode_4883c408 :
    decode [0x48,0x83,0xc4,0x08] = some (.ordinary ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩) := rfl

theorem decode_415f :
    decode [0x41,0x5f] = some (.ordinary ⟨.pop .q (.reg .r15), 2⟩) := rfl

theorem decode_415e :
    decode [0x41,0x5e] = some (.ordinary ⟨.pop .q (.reg .r14), 2⟩) := rfl

theorem decode_415d :
    decode [0x41,0x5d] = some (.ordinary ⟨.pop .q (.reg .r13), 2⟩) := rfl

theorem decode_415c :
    decode [0x41,0x5c] = some (.ordinary ⟨.pop .q (.reg .r12), 2⟩) := rfl

theorem decode_5d :
    decode [0x5d] = some (.ordinary ⟨.pop .q (.reg .rbp), 1⟩) := rfl

theorem decode_5b :
    decode [0x5b] = some (.ordinary ⟨.pop .q (.reg .rbx), 1⟩) := rfl

theorem decode_c3 :
    decode [0xc3] = some (.ordinary ⟨.ret, 1⟩) := rfl

theorem decode_7413 :
    decode [0x74,0x13] = some (.ordinary ⟨.jcc .e 19, 2⟩) := rfl

theorem decode_e8d6a00000 :
    decode [0xe8,0xd6,0xa0,0x00,0x00] = some (.ordinary ⟨.call (.rel 41174), 5⟩) := rfl

theorem decode_894308 :
    decode [0x89,0x43,0x08] = some (.ordinary ⟨.mov .d (.mem {base := some .rbx, disp := 8}) (.reg .rax), 3⟩) := rfl

theorem decode_75ed :
    decode [0x75,0xed] = some (.ordinary ⟨.jcc .ne (-19), 2⟩) := rfl

theorem decode_ff25c8750000 :
    decode [0xff,0x25,0xc8,0x75,0x00,0x00] = some (.ordinary ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30152})), 6⟩) := rfl

theorem decode_4883ec28 :
    decode [0x48,0x83,0xec,0x28] = some (.ordinary ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩) := rfl

theorem decode_741b :
    decode [0x74,0x1b] = some (.ordinary ⟨.jcc .e 27, 2⟩) := rfl

theorem decode_488b0b :
    decode [0x48,0x8b,0x0b] = some (.ordinary ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx}), 3⟩) := rfl

theorem decode_e80c0b0000 :
    decode [0xe8,0x0c,0x0b,0x00,0x00] = some (.ordinary ⟨.call (.rel 2828), 5⟩) := rfl

theorem decode_e8140b0000 :
    decode [0xe8,0x14,0x0b,0x00,0x00] = some (.ordinary ⟨.call (.rel 2836), 5⟩) := rfl

theorem decode_89430c :
    decode [0x89,0x43,0x0c] = some (.ordinary ⟨.mov .d (.mem {base := some .rbx, disp := 12}) (.reg .rax), 3⟩) := rfl

theorem decode_75e5 :
    decode [0x75,0xe5] = some (.ordinary ⟨.jcc .ne (-27), 2⟩) := rfl

theorem decode_4883c428 :
    decode [0x48,0x83,0xc4,0x28] = some (.ordinary ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩) := rfl

theorem decode_ff252a150000 :
    decode [0xff,0x25,0x2a,0x15,0x00,0x00] = some (.ordinary ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5418})), 6⟩) := rfl

theorem decode_ff25f2140000 :
    decode [0xff,0x25,0xf2,0x14,0x00,0x00] = some (.ordinary ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5362})), 6⟩) := rfl

end Quic.ShellClose.X86_64
