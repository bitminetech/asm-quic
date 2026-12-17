import Expected.QuicShellUDPX86Decoder

namespace Quic.ShellUDP.X86_64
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

theorem decode_4883ec28 :
    decode [0x48,0x83,0xec,0x28] = some (.ordinary ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩) := rfl

theorem decode_4889fb :
    decode [0x48,0x89,0xfb] = some (.ordinary ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩) := rfl

theorem decode_488b6e08 :
    decode [0x48,0x8b,0x6e,0x08] = some (.ordinary ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi, disp := 8}), 4⟩) := rfl

theorem decode_4801f5 :
    decode [0x48,0x01,0xf5] = some (.ordinary ⟨.bin .add .q (.reg .rbp) (.reg .rsi), 3⟩) := rfl

theorem decode_4c8b6610 :
    decode [0x4c,0x8b,0x66,0x10] = some (.ordinary ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 16}), 4⟩) := rfl

theorem decode_4901ec :
    decode [0x49,0x01,0xec] = some (.ordinary ⟨.bin .add .q (.reg .r12) (.reg .rbp), 3⟩) := rfl

theorem decode_4c39e5 :
    decode [0x4c,0x39,0xe5] = some (.ordinary ⟨.bin .cmp .q (.reg .rbp) (.reg .r12), 3⟩) := rfl

theorem decode_7356 :
    decode [0x73,0x56] = some (.ordinary ⟨.jcc .ae 86, 2⟩) := rfl

theorem decode_4989ed :
    decode [0x49,0x89,0xed] = some (.ordinary ⟨.mov .q (.reg .r13) (.reg .rbp), 3⟩) := rfl

theorem decode_49036d00 :
    decode [0x49,0x03,0x6d,0x00] = some (.ordinary ⟨.bin .add .q (.reg .rbp) (.mem {base := some .r13}), 4⟩) := rfl

theorem decode_49837d0801 :
    decode [0x49,0x83,0x7d,0x08,0x01] = some (.ordinary ⟨.bin .cmp .q (.mem {base := some .r13, disp := 8}) (.imm 1), 5⟩) := rfl

theorem decode_75ed :
    decode [0x75,0xed] = some (.ordinary ⟨.jcc .ne (-19), 2⟩) := rfl

theorem decode_498b4510 :
    decode [0x49,0x8b,0x45,0x10] = some (.ordinary ⟨.mov .q (.reg .rax) (.mem {base := some .r13, disp := 16}), 4⟩) := rfl

theorem decode_483b4308 :
    decode [0x48,0x3b,0x43,0x08] = some (.ordinary ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rbx, disp := 8}), 4⟩) := rfl

theorem decode_73e3 :
    decode [0x73,0xe3] = some (.ordinary ⟨.jcc .ae (-29), 2⟩) := rfl

theorem decode_486bc028 :
    decode [0x48,0x6b,0xc0,0x28] = some (.ordinary ⟨.imulr .q .rax (.reg .rax) (some 40), 4⟩) := rfl

theorem decode_4c8b740310 :
    decode [0x4c,0x8b,0x74,0x03,0x10] = some (.ordinary ⟨.mov .q (.reg .r14) (.mem {base := some .rbx, index := some .rax, disp := 16}), 5⟩) := rfl

theorem decode_498d7d18 :
    decode [0x49,0x8d,0x7d,0x18] = some (.ordinary ⟨.lea .q .rdi {base := some .r13, disp := 24}, 4⟩) := rfl

theorem decode_488d3424 :
    decode [0x48,0x8d,0x34,0x24] = some (.ordinary ⟨.lea .q .rsi {base := some .rsp}, 4⟩) := rfl

theorem decode_488d542420 :
    decode [0x48,0x8d,0x54,0x24,0x20] = some (.ordinary ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩) := rfl

theorem decode_e829fdffff :
    decode [0xe8,0x29,0xfd,0xff,0xff] = some (.ordinary ⟨.call (.rel (-727)), 5⟩) := rfl

theorem decode_4c8b4c2420 :
    decode [0x4c,0x8b,0x4c,0x24,0x20] = some (.ordinary ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 32}), 5⟩) := rfl

theorem decode_4c89f7 :
    decode [0x4c,0x89,0xf7] = some (.ordinary ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩) := rfl

theorem decode_498d7540 :
    decode [0x49,0x8d,0x75,0x40] = some (.ordinary ⟨.lea .q .rsi {base := some .r13, disp := 64}, 4⟩) := rfl

theorem decode_498b5538 :
    decode [0x49,0x8b,0x55,0x38] = some (.ordinary ⟨.mov .q (.reg .rdx) (.mem {base := some .r13, disp := 56}), 4⟩) := rfl

theorem decode_41ba40000000 :
    decode [0x41,0xba,0x40,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .r10) (.imm 64), 6⟩) := rfl

theorem decode_4c8d0424 :
    decode [0x4c,0x8d,0x04,0x24] = some (.ordinary ⟨.lea .q .r8 {base := some .rsp}, 4⟩) := rfl

theorem decode_b82c000000 :
    decode [0xb8,0x2c,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rax) (.imm 44), 5⟩) := rfl

theorem decode_0f05 :
    decode [0x0f,0x05] = some .syscall := rfl

theorem decode_eba5 :
    decode [0xeb,0xa5] = some (.ordinary ⟨.jmp (.rel (-91)), 2⟩) := rfl

theorem decode_b800000000 :
    decode [0xb8,0x00,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rax) (.imm 0), 5⟩) := rfl

theorem decode_4883c428 :
    decode [0x48,0x83,0xc4,0x28] = some (.ordinary ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩) := rfl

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

theorem decode_7353 :
    decode [0x73,0x53] = some (.ordinary ⟨.jcc .ae 83, 2⟩) := rfl

theorem decode_e8d9fcffff :
    decode [0xe8,0xd9,0xfc,0xff,0xff] = some (.ordinary ⟨.call (.rel (-807)), 5⟩) := rfl

theorem decode_448b4c2420 :
    decode [0x44,0x8b,0x4c,0x24,0x20] = some (.ordinary ⟨.mov .d (.reg .r9) (.mem {base := some .rsp, disp := 32}), 5⟩) := rfl

theorem decode_4489f7 :
    decode [0x44,0x89,0xf7] = some (.ordinary ⟨.mov .d (.reg .rdi) (.reg .r14), 3⟩) := rfl

theorem decode_b980000000 :
    decode [0xb9,0x80,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rcx) (.imm 128), 5⟩) := rfl

theorem decode_e813a30000 :
    decode [0xe8,0x13,0xa3,0x00,0x00] = some (.ordinary ⟨.call (.rel 41747), 5⟩) := rfl

theorem decode_eba8 :
    decode [0xeb,0xa8] = some (.ordinary ⟨.jmp (.rel (-88)), 2⟩) := rfl

theorem decode_ff25d2750000 :
    decode [0xff,0x25,0xd2,0x75,0x00,0x00] = some (.ordinary ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30162})), 6⟩) := rfl

theorem decode_4883ec58 :
    decode [0x48,0x83,0xec,0x58] = some (.ordinary ⟨.bin .sub .q (.reg .rsp) (.imm 88), 4⟩) := rfl

theorem decode_488d742430 :
    decode [0x48,0x8d,0x74,0x24,0x30] = some (.ordinary ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩) := rfl

theorem decode_488d542428 :
    decode [0x48,0x8d,0x54,0x24,0x28] = some (.ordinary ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩) := rfl

theorem decode_e888fcffff :
    decode [0xe8,0x88,0xfc,0xff,0xff] = some (.ordinary ⟨.call (.rel (-888)), 5⟩) := rfl

theorem decode_488d442430 :
    decode [0x48,0x8d,0x44,0x24,0x30] = some (.ordinary ⟨.lea .q .rax {base := some .rsp, disp := 48}, 5⟩) := rfl

theorem decode_4889442420 :
    decode [0x48,0x89,0x44,0x24,0x20] = some (.ordinary ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩) := rfl

theorem decode_4c89f1 :
    decode [0x4c,0x89,0xf1] = some (.ordinary ⟨.mov .q (.reg .rcx) (.reg .r14), 3⟩) := rfl

theorem decode_498d5540 :
    decode [0x49,0x8d,0x55,0x40] = some (.ordinary ⟨.lea .q .rdx {base := some .r13, disp := 64}, 4⟩) := rfl

theorem decode_4d8b4538 :
    decode [0x4d,0x8b,0x45,0x38] = some (.ordinary ⟨.mov .q (.reg .r8) (.mem {base := some .r13, disp := 56}), 4⟩) := rfl

theorem decode_4531c9 :
    decode [0x45,0x31,0xc9] = some (.ordinary ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩) := rfl

theorem decode_e86b0d0000 :
    decode [0xe8,0x6b,0x0d,0x00,0x00] = some (.ordinary ⟨.call (.rel 3435), 5⟩) := rfl

theorem decode_4883c458 :
    decode [0x48,0x83,0xc4,0x58] = some (.ordinary ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩) := rfl

theorem decode_ff252a150000 :
    decode [0xff,0x25,0x2a,0x15,0x00,0x00] = some (.ordinary ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5418})), 6⟩) := rfl

end Quic.ShellUDP.X86_64
