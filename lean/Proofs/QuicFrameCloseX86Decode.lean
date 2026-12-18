import Expected.QuicFrameCloseX86Program
namespace Quic.FrameClose.X86_64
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

theorem decode_4889d3 :
    decode [0x48,0x89,0xd3] = some ⟨.mov .q (.reg .rbx) (.reg .rdx), 3⟩ := rfl

theorem decode_4889cd :
    decode [0x48,0x89,0xcd] = some ⟨.mov .q (.reg .rbp) (.reg .rcx), 3⟩ := rfl

theorem decode_4989f4 :
    decode [0x49,0x89,0xf4] = some ⟨.mov .q (.reg .r12) (.reg .rsi), 3⟩ := rfl

theorem decode_4889e2 :
    decode [0x48,0x89,0xe2] = some ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩ := rfl

theorem decode_e8b5f9ffff :
    decode [0xe8,0xb5,0xf9,0xff,0xff] = some ⟨.call (.rel (-1611)), 5⟩ := rfl

theorem decode_4885c0 :
    decode [0x48,0x85,0xc0] = some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ := rfl

theorem decode_753b :
    decode [0x75,0x3b] = some ⟨.jcc .ne 59, 2⟩ := rfl

theorem decode_498b442408 :
    decode [0x49,0x8b,0x44,0x24,0x08] = some ⟨.mov .q (.reg .rax) (.mem {base := some .r12, disp := 8}), 5⟩ := rfl

theorem decode_482b442418 :
    decode [0x48,0x2b,0x44,0x24,0x18] = some ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩ := rfl

theorem decode_483b442410 :
    decode [0x48,0x3b,0x44,0x24,0x10] = some ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsp, disp := 16}), 5⟩ := rfl

theorem decode_7225 :
    decode [0x72,0x25] = some ⟨.jcc .b 37, 2⟩ := rfl

theorem decode_48c7435802000000 :
    decode [0x48,0xc7,0x43,0x58,0x02,0x00,0x00,0x00] = some ⟨.mov .q (.mem {base := some .rbx, disp := 88}) (.imm 2), 8⟩ := rfl

theorem decode_4889df :
    decode [0x48,0x89,0xdf] = some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ := rfl

theorem decode_4889ee :
    decode [0x48,0x89,0xee] = some ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩ := rfl

theorem decode_49837c24101c :
    decode [0x49,0x83,0x7c,0x24,0x10,0x1c] = some ⟨.bin .cmp .q (.mem {base := some .r12, disp := 16}) (.imm 28), 6⟩ := rfl

theorem decode_7405 :
    decode [0x74,0x05] = some ⟨.jcc .e 5, 2⟩ := rfl

theorem decode_488d542408 :
    decode [0x48,0x8d,0x54,0x24,0x08] = some ⟨.lea .q .rdx {base := some .rsp, disp := 8}, 5⟩ := rfl

theorem decode_e8ecacffff :
    decode [0xe8,0xec,0xac,0xff,0xff] = some ⟨.call (.rel (-21268)), 5⟩ := rfl

theorem decode_eb05 :
    decode [0xeb,0x05] = some ⟨.jmp (.rel 5), 2⟩ := rfl

theorem decode_b802000000 :
    decode [0xb8,0x02,0x00,0x00,0x00] = some ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ := rfl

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

end Quic.FrameClose.X86_64
