import Expected.QuicShellBindX86Decoder

namespace Quic.ShellUDP.Bind.X86_64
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

theorem decode_4883ec38 :
    decode [0x48,0x83,0xec,0x38] = some (.ordinary ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩) := rfl

theorem decode_4889fb :
    decode [0x48,0x89,0xfb] = some (.ordinary ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩) := rfl

theorem decode_4889f5 :
    decode [0x48,0x89,0xf5] = some (.ordinary ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩) := rfl

theorem decode_4989d4 :
    decode [0x49,0x89,0xd4] = some (.ordinary ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩) := rfl

theorem decode_b801000000 :
    decode [0xb8,0x01,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rax) (.imm 1), 5⟩) := rfl

theorem decode_48837b0804 :
    decode [0x48,0x83,0x7b,0x08,0x04] = some (.ordinary ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 8}) (.imm 4), 5⟩) := rfl

theorem decode_0f8376010000 :
    decode [0x0f,0x83,0x76,0x01,0x00,0x00] = some (.ordinary ⟨.jcc .ae 374, 6⟩) := rfl

theorem decode_49c70424ffffffff :
    decode [0x49,0xc7,0x04,0x24,0xff,0xff,0xff,0xff] = some (.ordinary ⟨.mov .q (.mem {base := some .r12}) (.imm (-1)), 8⟩) := rfl

theorem decode_49c7442408ffffffff :
    decode [0x49,0xc7,0x44,0x24,0x08,0xff,0xff,0xff,0xff] = some (.ordinary ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.imm (-1)), 9⟩) := rfl

theorem decode_31c0 :
    decode [0x31,0xc0] = some (.ordinary ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩) := rfl

theorem decode_4989442410 :
    decode [0x49,0x89,0x44,0x24,0x10] = some (.ordinary ⟨.mov .q (.mem {base := some .r12, disp := 16}) (.reg .rax), 5⟩) := rfl

theorem decode_4989442418 :
    decode [0x49,0x89,0x44,0x24,0x18] = some (.ordinary ⟨.mov .q (.mem {base := some .r12, disp := 24}) (.reg .rax), 5⟩) := rfl

theorem decode_4989442420 :
    decode [0x49,0x89,0x44,0x24,0x20] = some (.ordinary ⟨.mov .q (.mem {base := some .r12, disp := 32}) (.reg .rax), 5⟩) := rfl

theorem decode_bf02000000 :
    decode [0xbf,0x02,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rdi) (.imm 2), 5⟩) := rfl

theorem decode_b80a000000 :
    decode [0xb8,0x0a,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rax) (.imm 10), 5⟩) := rfl

theorem decode_48837d0006 :
    decode [0x48,0x83,0x7d,0x00,0x06] = some (.ordinary ⟨.bin .cmp .q (.mem {base := some .rbp}) (.imm 6), 5⟩) := rfl

theorem decode_0f44f8 :
    decode [0x0f,0x44,0xf8] = some (.ordinary ⟨.cmov .e .d .rdi (.reg .rax), 3⟩) := rfl

theorem decode_be02080800 :
    decode [0xbe,0x02,0x08,0x08,0x00] = some (.ordinary ⟨.mov .d (.reg .rsi) (.imm 526338), 5⟩) := rfl

theorem decode_31d2 :
    decode [0x31,0xd2] = some (.ordinary ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩) := rfl

theorem decode_b829000000 :
    decode [0xb8,0x29,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rax) (.imm 41), 5⟩) := rfl

theorem decode_0f05 :
    decode [0x0f,0x05] = some .syscall := rfl

theorem decode_483d01f0ffff :
    decode [0x48,0x3d,0x01,0xf0,0xff,0xff] = some (.ordinary ⟨.bin .cmp .q (.reg .rax) (.imm (-4095)), 6⟩) := rfl

theorem decode_0f8323010000 :
    decode [0x0f,0x83,0x23,0x01,0x00,0x00] = some (.ordinary ⟨.jcc .ae 291, 6⟩) := rfl

theorem decode_4989c5 :
    decode [0x49,0x89,0xc5] = some (.ordinary ⟨.mov .q (.reg .r13) (.reg .rax), 3⟩) := rfl

theorem decode_752f :
    decode [0x75,0x2f] = some (.ordinary ⟨.jcc .ne 47, 2⟩) := rfl

theorem decode_c744242801000000 :
    decode [0xc7,0x44,0x24,0x28,0x01,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.mem {base := some .rsp, disp := 40}) (.imm 1), 8⟩) := rfl

theorem decode_4c89ef :
    decode [0x4c,0x89,0xef] = some (.ordinary ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩) := rfl

theorem decode_be29000000 :
    decode [0xbe,0x29,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rsi) (.imm 41), 5⟩) := rfl

theorem decode_ba1a000000 :
    decode [0xba,0x1a,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rdx) (.imm 26), 5⟩) := rfl

theorem decode_4c8d542428 :
    decode [0x4c,0x8d,0x54,0x24,0x28] = some (.ordinary ⟨.lea .q .r10 {base := some .rsp, disp := 40}, 5⟩) := rfl

theorem decode_41b804000000 :
    decode [0x41,0xb8,0x04,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .r8) (.imm 4), 6⟩) := rfl

theorem decode_b836000000 :
    decode [0xb8,0x36,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rax) (.imm 54), 5⟩) := rfl

theorem decode_85c0 :
    decode [0x85,0xc0] = some (.ordinary ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩) := rfl

theorem decode_0f85d6000000 :
    decode [0x0f,0x85,0xd6,0x00,0x00,0x00] = some (.ordinary ⟨.jcc .ne 214, 6⟩) := rfl

theorem decode_c744242800004000 :
    decode [0xc7,0x44,0x24,0x28,0x00,0x00,0x40,0x00] = some (.ordinary ⟨.mov .d (.mem {base := some .rsp, disp := 40}) (.imm 4194304), 8⟩) := rfl

theorem decode_be01000000 :
    decode [0xbe,0x01,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rsi) (.imm 1), 5⟩) := rfl

theorem decode_ba08000000 :
    decode [0xba,0x08,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rdx) (.imm 8), 5⟩) := rfl

theorem decode_ba07000000 :
    decode [0xba,0x07,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rdx) (.imm 7), 5⟩) := rfl

theorem decode_4889ef :
    decode [0x48,0x89,0xef] = some (.ordinary ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩) := rfl

theorem decode_488d3424 :
    decode [0x48,0x8d,0x34,0x24] = some (.ordinary ⟨.lea .q .rsi {base := some .rsp}, 4⟩) := rfl

theorem decode_488d542420 :
    decode [0x48,0x8d,0x54,0x24,0x20] = some (.ordinary ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩) := rfl

theorem decode_e82bfeffff :
    decode [0xe8,0x2b,0xfe,0xff,0xff] = some (.ordinary ⟨.call (.rel (-469)), 5⟩) := rfl

theorem decode_488b542420 :
    decode [0x48,0x8b,0x54,0x24,0x20] = some (.ordinary ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 5⟩) := rfl

theorem decode_b831000000 :
    decode [0xb8,0x31,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rax) (.imm 49), 5⟩) := rfl

theorem decode_7364 :
    decode [0x73,0x64] = some (.ordinary ⟨.jcc .ae 100, 2⟩) := rfl

theorem decode_c744242020000000 :
    decode [0xc7,0x44,0x24,0x20,0x20,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.mem {base := some .rsp, disp := 32}) (.imm 32), 8⟩) := rfl

theorem decode_b833000000 :
    decode [0xb8,0x33,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rax) (.imm 51), 5⟩) := rfl

theorem decode_7341 :
    decode [0x73,0x41] = some (.ordinary ⟨.jcc .ae 65, 2⟩) := rfl

theorem decode_488b4308 :
    decode [0x48,0x8b,0x43,0x08] = some (.ordinary ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 8}), 4⟩) := rfl

theorem decode_4c6bf028 :
    decode [0x4c,0x6b,0xf0,0x28] = some (.ordinary ⟨.imulr .q .r14 (.reg .rax) (some 40), 4⟩) := rfl

theorem decode_4e8d743310 :
    decode [0x4e,0x8d,0x74,0x33,0x10] = some (.ordinary ⟨.lea .q .r14 {base := some .rbx, index := some .r14, disp := 16}, 5⟩) := rfl

theorem decode_4d892e :
    decode [0x4d,0x89,0x2e] = some (.ordinary ⟨.mov .q (.mem {base := some .r14}) (.reg .r13), 3⟩) := rfl

theorem decode_498d7608 :
    decode [0x49,0x8d,0x76,0x08] = some (.ordinary ⟨.lea .q .rsi {base := some .r14, disp := 8}, 4⟩) := rfl

theorem decode_488d3c24 :
    decode [0x48,0x8d,0x3c,0x24] = some (.ordinary ⟨.lea .q .rdi {base := some .rsp}, 4⟩) := rfl

theorem decode_e830feffff :
    decode [0xe8,0x30,0xfe,0xff,0xff] = some (.ordinary ⟨.call (.rel (-464)), 5⟩) := rfl

theorem decode_49890424 :
    decode [0x49,0x89,0x04,0x24] = some (.ordinary ⟨.mov .q (.mem {base := some .r12}) (.reg .rax), 4⟩) := rfl

theorem decode_48ffc0 :
    decode [0x48,0xff,0xc0] = some (.ordinary ⟨.un .inc .q (.reg .rax), 3⟩) := rfl

theorem decode_48894308 :
    decode [0x48,0x89,0x43,0x08] = some (.ordinary ⟨.mov .q (.mem {base := some .rbx, disp := 8}) (.reg .rax), 4⟩) := rfl

theorem decode_498d742408 :
    decode [0x49,0x8d,0x74,0x24,0x08] = some (.ordinary ⟨.lea .q .rsi {base := some .r12, disp := 8}, 5⟩) := rfl

theorem decode_e813feffff :
    decode [0xe8,0x13,0xfe,0xff,0xff] = some (.ordinary ⟨.call (.rel (-493)), 5⟩) := rfl

theorem decode_b800000000 :
    decode [0xb8,0x00,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rax) (.imm 0), 5⟩) := rfl

theorem decode_eb19 :
    decode [0xeb,0x19] = some (.ordinary ⟨.jmp (.rel 25), 2⟩) := rfl

theorem decode_4d896c2408 :
    decode [0x4d,0x89,0x6c,0x24,0x08] = some (.ordinary ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .r13), 5⟩) := rfl

theorem decode_b803000000 :
    decode [0xb8,0x03,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rax) (.imm 3), 5⟩) := rfl

theorem decode_4883c438 :
    decode [0x48,0x83,0xc4,0x38] = some (.ordinary ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩) := rfl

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

theorem decode_0f83c9010000 :
    decode [0x0f,0x83,0xc9,0x01,0x00,0x00] = some (.ordinary ⟨.jcc .ae 457, 6⟩) := rfl

theorem decode_b81e000000 :
    decode [0xb8,0x1e,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rax) (.imm 30), 5⟩) := rfl

theorem decode_be02000000 :
    decode [0xbe,0x02,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rsi) (.imm 2), 5⟩) := rfl

theorem decode_e839a50000 :
    decode [0xe8,0x39,0xa5,0x00,0x00] = some (.ordinary ⟨.call (.rel 42297), 5⟩) := rfl

theorem decode_0f887c010000 :
    decode [0x0f,0x88,0x7c,0x01,0x00,0x00] = some (.ordinary ⟨.jcc .s 380, 6⟩) := rfl

theorem decode_4189c5 :
    decode [0x41,0x89,0xc5] = some (.ordinary ⟨.mov .d (.reg .r13) (.reg .rax), 3⟩) := rfl

theorem decode_4c892c24 :
    decode [0x4c,0x89,0x2c,0x24] = some (.ordinary ⟨.mov .q (.mem {base := some .rsp}) (.reg .r13), 4⟩) := rfl

theorem decode_48c744240804000000 :
    decode [0x48,0xc7,0x44,0x24,0x08,0x04,0x00,0x00,0x00] = some (.ordinary ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 4), 9⟩) := rfl

theorem decode_48c744241004000000 :
    decode [0x48,0xc7,0x44,0x24,0x10,0x04,0x00,0x00,0x00] = some (.ordinary ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 4), 9⟩) := rfl

theorem decode_488d742418 :
    decode [0x48,0x8d,0x74,0x24,0x18] = some (.ordinary ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩) := rfl

theorem decode_e86afeffff :
    decode [0xe8,0x6a,0xfe,0xff,0xff] = some (.ordinary ⟨.call (.rel (-406)), 5⟩) := rfl

theorem decode_4885c0 :
    decode [0x48,0x85,0xc0] = some (.ordinary ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩) := rfl

theorem decode_0f853a010000 :
    decode [0x0f,0x85,0x3a,0x01,0x00,0x00] = some (.ordinary ⟨.jcc .ne 314, 6⟩) := rfl

theorem decode_48837c241800 :
    decode [0x48,0x83,0x7c,0x24,0x18,0x00] = some (.ordinary ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 24}) (.imm 0), 6⟩) := rfl

theorem decode_0f852e010000 :
    decode [0x0f,0x85,0x2e,0x01,0x00,0x00] = some (.ordinary ⟨.jcc .ne 302, 6⟩) := rfl

theorem decode_48c744240802000000 :
    decode [0x48,0xc7,0x44,0x24,0x08,0x02,0x00,0x00,0x00] = some (.ordinary ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 2), 9⟩) := rfl

theorem decode_48c744241001000000 :
    decode [0x48,0xc7,0x44,0x24,0x10,0x01,0x00,0x00,0x00] = some (.ordinary ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 1), 9⟩) := rfl

theorem decode_e835feffff :
    decode [0xe8,0x35,0xfe,0xff,0xff] = some (.ordinary ⟨.call (.rel (-459)), 5⟩) := rfl

theorem decode_0f8505010000 :
    decode [0x0f,0x85,0x05,0x01,0x00,0x00] = some (.ordinary ⟨.jcc .ne 261, 6⟩) := rfl

theorem decode_0f85f9000000 :
    decode [0x0f,0x85,0xf9,0x00,0x00,0x00] = some (.ordinary ⟨.jcc .ne 249, 6⟩) := rfl

theorem decode_752d :
    decode [0x75,0x2d] = some (.ordinary ⟨.jcc .ne 45, 2⟩) := rfl

theorem decode_4489ef :
    decode [0x44,0x89,0xef] = some (.ordinary ⟨.mov .d (.reg .rdi) (.reg .r13), 3⟩) := rfl

theorem decode_ba1b000000 :
    decode [0xba,0x1b,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rdx) (.imm 27), 5⟩) := rfl

theorem decode_488d4c2428 :
    decode [0x48,0x8d,0x4c,0x24,0x28] = some (.ordinary ⟨.lea .q .rcx {base := some .rsp, disp := 40}, 5⟩) := rfl

theorem decode_e88ea40000 :
    decode [0xe8,0x8e,0xa4,0x00,0x00] = some (.ordinary ⟨.call (.rel 42126), 5⟩) := rfl

theorem decode_0f85c5000000 :
    decode [0x0f,0x85,0xc5,0x00,0x00,0x00] = some (.ordinary ⟨.jcc .ne 197, 6⟩) := rfl

theorem decode_beffff0000 :
    decode [0xbe,0xff,0xff,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rsi) (.imm 65535), 5⟩) := rfl

theorem decode_ba02100000 :
    decode [0xba,0x02,0x10,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rdx) (.imm 4098), 5⟩) := rfl

theorem decode_e861a40000 :
    decode [0xe8,0x61,0xa4,0x00,0x00] = some (.ordinary ⟨.call (.rel 42081), 5⟩) := rfl

theorem decode_ba01100000 :
    decode [0xba,0x01,0x10,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rdx) (.imm 4097), 5⟩) := rfl

theorem decode_e844a40000 :
    decode [0xe8,0x44,0xa4,0x00,0x00] = some (.ordinary ⟨.call (.rel 42052), 5⟩) := rfl

theorem decode_e8c9fdffff :
    decode [0xe8,0xc9,0xfd,0xff,0xff] = some (.ordinary ⟨.call (.rel (-567)), 5⟩) := rfl

theorem decode_8b542420 :
    decode [0x8b,0x54,0x24,0x20] = some (.ordinary ⟨.mov .d (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 4⟩) := rfl

theorem decode_e81da40000 :
    decode [0xe8,0x1d,0xa4,0x00,0x00] = some (.ordinary ⟨.call (.rel 42013), 5⟩) := rfl

theorem decode_785e :
    decode [0x78,0x5e] = some (.ordinary ⟨.jcc .s 94, 2⟩) := rfl

theorem decode_e8faa30000 :
    decode [0xe8,0xfa,0xa3,0x00,0x00] = some (.ordinary ⟨.call (.rel 41978), 5⟩) := rfl

theorem decode_7841 :
    decode [0x78,0x41] = some (.ordinary ⟨.jcc .s 65, 2⟩) := rfl

theorem decode_e8dbfdffff :
    decode [0xe8,0xdb,0xfd,0xff,0xff] = some (.ordinary ⟨.call (.rel (-549)), 5⟩) := rfl

theorem decode_e8befdffff :
    decode [0xe8,0xbe,0xfd,0xff,0xff] = some (.ordinary ⟨.call (.rel (-578)), 5⟩) := rfl

theorem decode_eb17 :
    decode [0xeb,0x17] = some (.ordinary ⟨.jmp (.rel 23), 2⟩) := rfl

theorem decode_e884a30000 :
    decode [0xe8,0x84,0xa3,0x00,0x00] = some (.ordinary ⟨.call (.rel 41860), 5⟩) := rfl

theorem decode_4189442410 :
    decode [0x41,0x89,0x44,0x24,0x10] = some (.ordinary ⟨.mov .d (.mem {base := some .r12, disp := 16}) (.reg .rax), 5⟩) := rfl

theorem decode_ff25da750000 :
    decode [0xff,0x25,0xda,0x75,0x00,0x00] = some (.ordinary ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30170})), 6⟩) := rfl

theorem decode_ff25d8750000 :
    decode [0xff,0x25,0xd8,0x75,0x00,0x00] = some (.ordinary ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30168})), 6⟩) := rfl

theorem decode_ff25d6750000 :
    decode [0xff,0x25,0xd6,0x75,0x00,0x00] = some (.ordinary ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30166})), 6⟩) := rfl

theorem decode_ff25d4750000 :
    decode [0xff,0x25,0xd4,0x75,0x00,0x00] = some (.ordinary ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30164})), 6⟩) := rfl

theorem decode_ff25c8750000 :
    decode [0xff,0x25,0xc8,0x75,0x00,0x00] = some (.ordinary ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30152})), 6⟩) := rfl

theorem decode_4883ec58 :
    decode [0x48,0x83,0xec,0x58] = some (.ordinary ⟨.bin .sub .q (.reg .rsp) (.imm 88), 4⟩) := rfl

theorem decode_e812feffff :
    decode [0xe8,0x12,0xfe,0xff,0xff] = some (.ordinary ⟨.call (.rel (-494)), 5⟩) := rfl

theorem decode_0f8595010000 :
    decode [0x0f,0x85,0x95,0x01,0x00,0x00] = some (.ordinary ⟨.jcc .ne 405, 6⟩) := rfl

theorem decode_49c744242001000000 :
    decode [0x49,0xc7,0x44,0x24,0x20,0x01,0x00,0x00,0x00] = some (.ordinary ⟨.mov .q (.mem {base := some .r12, disp := 32}) (.imm 1), 9⟩) := rfl

theorem decode_b902000000 :
    decode [0xb9,0x02,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rcx) (.imm 2), 5⟩) := rfl

theorem decode_b817000000 :
    decode [0xb8,0x17,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rax) (.imm 23), 5⟩) := rfl

theorem decode_0f44c8 :
    decode [0x0f,0x44,0xc8] = some (.ordinary ⟨.cmov .e .d .rcx (.reg .rax), 3⟩) := rfl

theorem decode_ba02000000 :
    decode [0xba,0x02,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rdx) (.imm 2), 5⟩) := rfl

theorem decode_41b811000000 :
    decode [0x41,0xb8,0x11,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .r8) (.imm 17), 6⟩) := rfl

theorem decode_e8ef0e0000 :
    decode [0xe8,0xef,0x0e,0x00,0x00] = some (.ordinary ⟨.call (.rel 3823), 5⟩) := rfl

theorem decode_4883f8ff :
    decode [0x48,0x83,0xf8,0xff] = some (.ordinary ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩) := rfl

theorem decode_0f8456010000 :
    decode [0x0f,0x84,0x56,0x01,0x00,0x00] = some (.ordinary ⟨.jcc .e 342, 6⟩) := rfl

theorem decode_c744245401000000 :
    decode [0xc7,0x44,0x24,0x54,0x01,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.mem {base := some .rsp, disp := 84}) (.imm 1), 8⟩) := rfl

theorem decode_4c89e9 :
    decode [0x4c,0x89,0xe9] = some (.ordinary ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩) := rfl

theorem decode_ba7e660480 :
    decode [0xba,0x7e,0x66,0x04,0x80] = some (.ordinary ⟨.mov .d (.reg .rdx) (.imm 2147772030), 5⟩) := rfl

theorem decode_4c8d442454 :
    decode [0x4c,0x8d,0x44,0x24,0x54] = some (.ordinary ⟨.lea .q .r8 {base := some .rsp, disp := 84}, 5⟩) := rfl

theorem decode_e8d80e0000 :
    decode [0xe8,0xd8,0x0e,0x00,0x00] = some (.ordinary ⟨.call (.rel 3800), 5⟩) := rfl

theorem decode_0f851f010000 :
    decode [0x0f,0x85,0x1f,0x01,0x00,0x00] = some (.ordinary ⟨.jcc .ne 287, 6⟩) := rfl

theorem decode_4c896c2430 :
    decode [0x4c,0x89,0x6c,0x24,0x30] = some (.ordinary ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .r13), 5⟩) := rfl

theorem decode_488d7c2430 :
    decode [0x48,0x8d,0x7c,0x24,0x30] = some (.ordinary ⟨.lea .q .rdi {base := some .rsp, disp := 48}, 5⟩) := rfl

theorem decode_488d742438 :
    decode [0x48,0x8d,0x74,0x24,0x38] = some (.ordinary ⟨.lea .q .rsi {base := some .rsp, disp := 56}, 5⟩) := rfl

theorem decode_e8bcfdffff :
    decode [0xe8,0xbc,0xfd,0xff,0xff] = some (.ordinary ⟨.call (.rel (-580)), 5⟩) := rfl

theorem decode_7531 :
    decode [0x75,0x31] = some (.ordinary ⟨.jcc .ne 49, 2⟩) := rfl

theorem decode_ba29000000 :
    decode [0xba,0x29,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rdx) (.imm 41), 5⟩) := rfl

theorem decode_41b81b000000 :
    decode [0x41,0xb8,0x1b,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .r8) (.imm 27), 6⟩) := rfl

theorem decode_4c8d4c2454 :
    decode [0x4c,0x8d,0x4c,0x24,0x54] = some (.ordinary ⟨.lea .q .r9 {base := some .rsp, disp := 84}, 5⟩) := rfl

theorem decode_48c744242004000000 :
    decode [0x48,0xc7,0x44,0x24,0x20,0x04,0x00,0x00,0x00] = some (.ordinary ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 4), 9⟩) := rfl

theorem decode_e89c0e0000 :
    decode [0xe8,0x9c,0x0e,0x00,0x00] = some (.ordinary ⟨.call (.rel 3740), 5⟩) := rfl

theorem decode_0f85d3000000 :
    decode [0x0f,0x85,0xd3,0x00,0x00,0x00] = some (.ordinary ⟨.jcc .ne 211, 6⟩) := rfl

theorem decode_c744245400004000 :
    decode [0xc7,0x44,0x24,0x54,0x00,0x00,0x40,0x00] = some (.ordinary ⟨.mov .d (.mem {base := some .rsp, disp := 84}) (.imm 4194304), 8⟩) := rfl

theorem decode_baffff0000 :
    decode [0xba,0xff,0xff,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rdx) (.imm 65535), 5⟩) := rfl

theorem decode_41b802100000 :
    decode [0x41,0xb8,0x02,0x10,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .r8) (.imm 4098), 6⟩) := rfl

theorem decode_e86b0e0000 :
    decode [0xe8,0x6b,0x0e,0x00,0x00] = some (.ordinary ⟨.call (.rel 3691), 5⟩) := rfl

theorem decode_41b801100000 :
    decode [0x41,0xb8,0x01,0x10,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .r8) (.imm 4097), 6⟩) := rfl

theorem decode_e84a0e0000 :
    decode [0xe8,0x4a,0x0e,0x00,0x00] = some (.ordinary ⟨.call (.rel 3658), 5⟩) := rfl

theorem decode_488d742430 :
    decode [0x48,0x8d,0x74,0x24,0x30] = some (.ordinary ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩) := rfl

theorem decode_488d542450 :
    decode [0x48,0x8d,0x54,0x24,0x50] = some (.ordinary ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩) := rfl

theorem decode_e888fdffff :
    decode [0xe8,0x88,0xfd,0xff,0xff] = some (.ordinary ⟨.call (.rel (-632)), 5⟩) := rfl

theorem decode_488d542430 :
    decode [0x48,0x8d,0x54,0x24,0x30] = some (.ordinary ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩) := rfl

theorem decode_448b442450 :
    decode [0x44,0x8b,0x44,0x24,0x50] = some (.ordinary ⟨.mov .d (.reg .r8) (.mem {base := some .rsp, disp := 80}), 5⟩) := rfl

theorem decode_e8360e0000 :
    decode [0xe8,0x36,0x0e,0x00,0x00] = some (.ordinary ⟨.call (.rel 3638), 5⟩) := rfl

theorem decode_7561 :
    decode [0x75,0x61] = some (.ordinary ⟨.jcc .ne 97, 2⟩) := rfl

theorem decode_c744245020000000 :
    decode [0xc7,0x44,0x24,0x50,0x20,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.mem {base := some .rsp, disp := 80}) (.imm 32), 8⟩) := rfl

theorem decode_4c8d442450 :
    decode [0x4c,0x8d,0x44,0x24,0x50] = some (.ordinary ⟨.lea .q .r8 {base := some .rsp, disp := 80}, 5⟩) := rfl

theorem decode_e8280e0000 :
    decode [0xe8,0x28,0x0e,0x00,0x00] = some (.ordinary ⟨.call (.rel 3624), 5⟩) := rfl

theorem decode_7543 :
    decode [0x75,0x43] = some (.ordinary ⟨.jcc .ne 67, 2⟩) := rfl

theorem decode_e896fdffff :
    decode [0xe8,0x96,0xfd,0xff,0xff] = some (.ordinary ⟨.call (.rel (-618)), 5⟩) := rfl

theorem decode_e878fdffff :
    decode [0xe8,0x78,0xfd,0xff,0xff] = some (.ordinary ⟨.call (.rel (-648)), 5⟩) := rfl

theorem decode_eb21 :
    decode [0xeb,0x21] = some (.ordinary ⟨.jmp (.rel 33), 2⟩) := rfl

theorem decode_e8e40d0000 :
    decode [0xe8,0xe4,0x0d,0x00,0x00] = some (.ordinary ⟨.call (.rel 3556), 5⟩) := rfl

theorem decode_e8ea0d0000 :
    decode [0xe8,0xea,0x0d,0x00,0x00] = some (.ordinary ⟨.call (.rel 3562), 5⟩) := rfl

theorem decode_4189442418 :
    decode [0x41,0x89,0x44,0x24,0x18] = some (.ordinary ⟨.mov .d (.mem {base := some .r12, disp := 24}) (.reg .rax), 5⟩) := rfl

theorem decode_4883c458 :
    decode [0x48,0x83,0xc4,0x58] = some (.ordinary ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩) := rfl

theorem decode_ff25aa150000 :
    decode [0xff,0x25,0xaa,0x15,0x00,0x00] = some (.ordinary ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5546})), 6⟩) := rfl

theorem decode_ff2582150000 :
    decode [0xff,0x25,0x82,0x15,0x00,0x00] = some (.ordinary ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5506})), 6⟩) := rfl

theorem decode_ff2542150000 :
    decode [0xff,0x25,0x42,0x15,0x00,0x00] = some (.ordinary ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5442})), 6⟩) := rfl

theorem decode_ff252a150000 :
    decode [0xff,0x25,0x2a,0x15,0x00,0x00] = some (.ordinary ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5418})), 6⟩) := rfl

theorem decode_ff25f2140000 :
    decode [0xff,0x25,0xf2,0x14,0x00,0x00] = some (.ordinary ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5362})), 6⟩) := rfl

theorem decode_ff257a150000 :
    decode [0xff,0x25,0x7a,0x15,0x00,0x00] = some (.ordinary ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5498})), 6⟩) := rfl

end Quic.ShellUDP.Bind.X86_64
