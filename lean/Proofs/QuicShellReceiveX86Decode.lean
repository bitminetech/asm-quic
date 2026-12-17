import Expected.QuicShellReceiveX86Decoder

namespace Quic.ShellUDP.Receive.X86_64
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

theorem decode_4889f5 :
    decode [0x48,0x89,0xf5] = some (.ordinary ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩) := rfl

theorem decode_4531e4 :
    decode [0x45,0x31,0xe4] = some (.ordinary ⟨.bin .xor .d (.reg .r12) (.reg .r12), 3⟩) := rfl

theorem decode_4c3b6308 :
    decode [0x4c,0x3b,0x63,0x08] = some (.ordinary ⟨.bin .cmp .q (.reg .r12) (.mem {base := some .rbx, disp := 8}), 4⟩) := rfl

theorem decode_0f838d000000 :
    decode [0x0f,0x83,0x8d,0x00,0x00,0x00] = some (.ordinary ⟨.jcc .ae 141, 6⟩) := rfl

theorem decode_496bc428 :
    decode [0x49,0x6b,0xc4,0x28] = some (.ordinary ⟨.imulr .q .rax (.reg .r12) (some 40), 4⟩) := rfl

theorem decode_4c8b6c0310 :
    decode [0x4c,0x8b,0x6c,0x03,0x10] = some (.ordinary ⟨.mov .q (.reg .r13) (.mem {base := some .rbx, index := some .rax, disp := 16}), 5⟩) := rfl

theorem decode_488b4500 :
    decode [0x48,0x8b,0x45,0x00] = some (.ordinary ⟨.mov .q (.reg .rax) (.mem {base := some .rbp}), 4⟩) := rfl

theorem decode_488b4d10 :
    decode [0x48,0x8b,0x4d,0x10] = some (.ordinary ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 16}), 4⟩) := rfl

theorem decode_48034d08 :
    decode [0x48,0x03,0x4d,0x08] = some (.ordinary ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rbp, disp := 8}), 4⟩) := rfl

theorem decode_4829c8 :
    decode [0x48,0x29,0xc8] = some (.ordinary ⟨.bin .sub .q (.reg .rax) (.reg .rcx), 3⟩) := rfl

theorem decode_483d40080000 :
    decode [0x48,0x3d,0x40,0x08,0x00,0x00] = some (.ordinary ⟨.bin .cmp .q (.reg .rax) (.imm 2112), 6⟩) := rfl

theorem decode_726d :
    decode [0x72,0x6d] = some (.ordinary ⟨.jcc .b 109, 2⟩) := rfl

theorem decode_4c8d740d00 :
    decode [0x4c,0x8d,0x74,0x0d,0x00] = some (.ordinary ⟨.lea .q .r14 {base := some .rbp, index := some .rcx}, 5⟩) := rfl

theorem decode_c744242020000000 :
    decode [0xc7,0x44,0x24,0x20,0x20,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.mem {base := some .rsp, disp := 32}) (.imm 32), 8⟩) := rfl

theorem decode_4c89ef :
    decode [0x4c,0x89,0xef] = some (.ordinary ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩) := rfl

theorem decode_498d7640 :
    decode [0x49,0x8d,0x76,0x40] = some (.ordinary ⟨.lea .q .rsi {base := some .r14, disp := 64}, 4⟩) := rfl

theorem decode_ba00080000 :
    decode [0xba,0x00,0x08,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rdx) (.imm 2048), 5⟩) := rfl

theorem decode_41ba40000000 :
    decode [0x41,0xba,0x40,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .r10) (.imm 64), 6⟩) := rfl

theorem decode_4c8d0424 :
    decode [0x4c,0x8d,0x04,0x24] = some (.ordinary ⟨.lea .q .r8 {base := some .rsp}, 4⟩) := rfl

theorem decode_4c8d4c2420 :
    decode [0x4c,0x8d,0x4c,0x24,0x20] = some (.ordinary ⟨.lea .q .r9 {base := some .rsp, disp := 32}, 5⟩) := rfl

theorem decode_b82d000000 :
    decode [0xb8,0x2d,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rax) (.imm 45), 5⟩) := rfl

theorem decode_0f05 :
    decode [0x0f,0x05] = some .syscall := rfl

theorem decode_483d01f0ffff :
    decode [0x48,0x3d,0x01,0xf0,0xff,0xff] = some (.ordinary ⟨.bin .cmp .q (.reg .rax) (.imm (-4095)), 6⟩) := rfl

theorem decode_732e :
    decode [0x73,0x2e] = some (.ordinary ⟨.jcc .ae 46, 2⟩) := rfl

theorem decode_49894638 :
    decode [0x49,0x89,0x46,0x38] = some (.ordinary ⟨.mov .q (.mem {base := some .r14, disp := 56}) (.reg .rax), 4⟩) := rfl

theorem decode_4883c047 :
    decode [0x48,0x83,0xc0,0x47] = some (.ordinary ⟨.bin .add .q (.reg .rax) (.imm 71), 4⟩) := rfl

theorem decode_4883e0f8 :
    decode [0x48,0x83,0xe0,0xf8] = some (.ordinary ⟨.bin .and .q (.reg .rax) (.imm (-8)), 4⟩) := rfl

theorem decode_498906 :
    decode [0x49,0x89,0x06] = some (.ordinary ⟨.mov .q (.mem {base := some .r14}) (.reg .rax), 3⟩) := rfl

theorem decode_49c7460801000000 :
    decode [0x49,0xc7,0x46,0x08,0x01,0x00,0x00,0x00] = some (.ordinary ⟨.mov .q (.mem {base := some .r14, disp := 8}) (.imm 1), 8⟩) := rfl

theorem decode_4d896610 :
    decode [0x4d,0x89,0x66,0x10] = some (.ordinary ⟨.mov .q (.mem {base := some .r14, disp := 16}) (.reg .r12), 4⟩) := rfl

theorem decode_48014510 :
    decode [0x48,0x01,0x45,0x10] = some (.ordinary ⟨.bin .add .q (.mem {base := some .rbp, disp := 16}) (.reg .rax), 4⟩) := rfl

theorem decode_498d7618 :
    decode [0x49,0x8d,0x76,0x18] = some (.ordinary ⟨.lea .q .rsi {base := some .r14, disp := 24}, 4⟩) := rfl

theorem decode_488d3c24 :
    decode [0x48,0x8d,0x3c,0x24] = some (.ordinary ⟨.lea .q .rdi {base := some .rsp}, 4⟩) := rfl

theorem decode_e8acfcffff :
    decode [0xe8,0xac,0xfc,0xff,0xff] = some (.ordinary ⟨.call (.rel (-852)), 5⟩) := rfl

theorem decode_eb84 :
    decode [0xeb,0x84] = some (.ordinary ⟨.jmp (.rel (-124)), 2⟩) := rfl

theorem decode_49ffc4 :
    decode [0x49,0xff,0xc4] = some (.ordinary ⟨.un .inc .q (.reg .r12), 3⟩) := rfl

theorem decode_e969ffffff :
    decode [0xe9,0x69,0xff,0xff,0xff] = some (.ordinary ⟨.jmp (.rel (-151)), 5⟩) := rfl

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

theorem decode_0f8387000000 :
    decode [0x0f,0x83,0x87,0x00,0x00,0x00] = some (.ordinary ⟨.jcc .ae 135, 6⟩) := rfl

theorem decode_7267 :
    decode [0x72,0x67] = some (.ordinary ⟨.jcc .b 103, 2⟩) := rfl

theorem decode_4489ef :
    decode [0x44,0x89,0xef] = some (.ordinary ⟨.mov .d (.reg .rdi) (.reg .r13), 3⟩) := rfl

theorem decode_b980000000 :
    decode [0xb9,0x80,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .rcx) (.imm 128), 5⟩) := rfl

theorem decode_e885a20000 :
    decode [0xe8,0x85,0xa2,0x00,0x00] = some (.ordinary ⟨.call (.rel 41605), 5⟩) := rfl

theorem decode_4885c0 :
    decode [0x48,0x85,0xc0] = some (.ordinary ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩) := rfl

theorem decode_782e :
    decode [0x78,0x2e] = some (.ordinary ⟨.jcc .s 46, 2⟩) := rfl

theorem decode_e862fcffff :
    decode [0xe8,0x62,0xfc,0xff,0xff] = some (.ordinary ⟨.call (.rel (-926)), 5⟩) := rfl

theorem decode_eb8a :
    decode [0xeb,0x8a] = some (.ordinary ⟨.jmp (.rel (-118)), 2⟩) := rfl

theorem decode_e96fffffff :
    decode [0xe9,0x6f,0xff,0xff,0xff] = some (.ordinary ⟨.jmp (.rel (-145)), 5⟩) := rfl

theorem decode_ff25d0750000 :
    decode [0xff,0x25,0xd0,0x75,0x00,0x00] = some (.ordinary ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30160})), 6⟩) := rfl

theorem decode_4883ec58 :
    decode [0x48,0x83,0xec,0x58] = some (.ordinary ⟨.bin .sub .q (.reg .rsp) (.imm 88), 4⟩) := rfl

theorem decode_0f8397000000 :
    decode [0x0f,0x83,0x97,0x00,0x00,0x00] = some (.ordinary ⟨.jcc .ae 151, 6⟩) := rfl

theorem decode_7277 :
    decode [0x72,0x77] = some (.ordinary ⟨.jcc .b 119, 2⟩) := rfl

theorem decode_c744245020000000 :
    decode [0xc7,0x44,0x24,0x50,0x20,0x00,0x00,0x00] = some (.ordinary ⟨.mov .d (.mem {base := some .rsp, disp := 80}) (.imm 32), 8⟩) := rfl

theorem decode_4c89e9 :
    decode [0x4c,0x89,0xe9] = some (.ordinary ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩) := rfl

theorem decode_498d5640 :
    decode [0x49,0x8d,0x56,0x40] = some (.ordinary ⟨.lea .q .rdx {base := some .r14, disp := 64}, 4⟩) := rfl

theorem decode_41b800080000 :
    decode [0x41,0xb8,0x00,0x08,0x00,0x00] = some (.ordinary ⟨.mov .d (.reg .r8) (.imm 2048), 6⟩) := rfl

theorem decode_4531c9 :
    decode [0x45,0x31,0xc9] = some (.ordinary ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩) := rfl

theorem decode_488d442430 :
    decode [0x48,0x8d,0x44,0x24,0x30] = some (.ordinary ⟨.lea .q .rax {base := some .rsp, disp := 48}, 5⟩) := rfl

theorem decode_4889442420 :
    decode [0x48,0x89,0x44,0x24,0x20] = some (.ordinary ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩) := rfl

theorem decode_488d442450 :
    decode [0x48,0x8d,0x44,0x24,0x50] = some (.ordinary ⟨.lea .q .rax {base := some .rsp, disp := 80}, 5⟩) := rfl

theorem decode_4889442428 :
    decode [0x48,0x89,0x44,0x24,0x28] = some (.ordinary ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩) := rfl

theorem decode_e8e90c0000 :
    decode [0xe8,0xe9,0x0c,0x00,0x00] = some (.ordinary ⟨.call (.rel 3305), 5⟩) := rfl

theorem decode_83f8ff :
    decode [0x83,0xf8,0xff] = some (.ordinary ⟨.bin .cmp .d (.reg .rax) (.imm (-1)), 3⟩) := rfl

theorem decode_7434 :
    decode [0x74,0x34] = some (.ordinary ⟨.jcc .e 52, 2⟩) := rfl

theorem decode_89c0 :
    decode [0x89,0xc0] = some (.ordinary ⟨.mov .d (.reg .rax) (.reg .rax), 2⟩) := rfl

theorem decode_488d7c2430 :
    decode [0x48,0x8d,0x7c,0x24,0x30] = some (.ordinary ⟨.lea .q .rdi {base := some .rsp, disp := 48}, 5⟩) := rfl

theorem decode_e805fcffff :
    decode [0xe8,0x05,0xfc,0xff,0xff] = some (.ordinary ⟨.call (.rel (-1019)), 5⟩) := rfl

theorem decode_e97affffff :
    decode [0xe9,0x7a,0xff,0xff,0xff] = some (.ordinary ⟨.jmp (.rel (-134)), 5⟩) := rfl

theorem decode_e95fffffff :
    decode [0xe9,0x5f,0xff,0xff,0xff] = some (.ordinary ⟨.jmp (.rel (-161)), 5⟩) := rfl

theorem decode_4883c458 :
    decode [0x48,0x83,0xc4,0x58] = some (.ordinary ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩) := rfl

theorem decode_ff2512150000 :
    decode [0xff,0x25,0x12,0x15,0x00,0x00] = some (.ordinary ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5394})), 6⟩) := rfl

end Quic.ShellUDP.Receive.X86_64
