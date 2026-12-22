import Expected.QuicSendVNX86Program

namespace Quic.SendVN.X86_64
open X86 Quic.SendVN.Registered
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

theorem dec0 : decode ((x86Image.drop 0).take (width 0)) = some ⟨.push .q (.reg .rbx), 1⟩ := by
  rw [show ((x86Image.drop 0).take (width 0)) = [0x53] by decide +kernel]
  rfl

theorem dec1 : decode ((x86Image.drop 1).take (width 1)) = some ⟨.push .q (.reg .rbp), 1⟩ := by
  rw [show ((x86Image.drop 1).take (width 1)) = [0x55] by decide +kernel]
  rfl

theorem dec2 : decode ((x86Image.drop 2).take (width 2)) = some ⟨.push .q (.reg .r12), 2⟩ := by
  rw [show ((x86Image.drop 2).take (width 2)) = [0x41,0x54] by decide +kernel]
  rfl

theorem dec4 : decode ((x86Image.drop 4).take (width 4)) = some ⟨.push .q (.reg .r13), 2⟩ := by
  rw [show ((x86Image.drop 4).take (width 4)) = [0x41,0x55] by decide +kernel]
  rfl

theorem dec6 : decode ((x86Image.drop 6).take (width 6)) = some ⟨.push .q (.reg .r14), 2⟩ := by
  rw [show ((x86Image.drop 6).take (width 6)) = [0x41,0x56] by decide +kernel]
  rfl

theorem dec8 : decode ((x86Image.drop 8).take (width 8)) = some ⟨.push .q (.reg .r15), 2⟩ := by
  rw [show ((x86Image.drop 8).take (width 8)) = [0x41,0x57] by decide +kernel]
  rfl

theorem dec10 : decode ((x86Image.drop 10).take (width 10)) = some ⟨.bin .sub .q (.reg .rsp) (.imm 88), 4⟩ := by
  rw [show ((x86Image.drop 10).take (width 10)) = [0x48,0x83,0xec,0x58] by decide +kernel]
  rfl

theorem dec14 : decode ((x86Image.drop 14).take (width 14)) = some ⟨.mov .q (.reg .rbp) (.reg .rdi), 3⟩ := by
  rw [show ((x86Image.drop 14).take (width 14)) = [0x48,0x89,0xfd] by decide +kernel]
  rfl

theorem dec17 : decode ((x86Image.drop 17).take (width 17)) = some ⟨.mov .q (.reg .r12) (.reg .rsi), 3⟩ := by
  rw [show ((x86Image.drop 17).take (width 17)) = [0x49,0x89,0xf4] by decide +kernel]
  rfl

theorem dec20 : decode ((x86Image.drop 20).take (width 20)) = some ⟨.mov .q (.reg .r13) (.mem {base := some .rbp, disp := 8}), 4⟩ := by
  rw [show ((x86Image.drop 20).take (width 20)) = [0x4c,0x8b,0x6d,0x08] by decide +kernel]
  rfl

theorem dec24 : decode ((x86Image.drop 24).take (width 24)) = some ⟨.bin .add .q (.reg .r13) (.mem {base := some .rbp, disp := 24}), 4⟩ := by
  rw [show ((x86Image.drop 24).take (width 24)) = [0x4c,0x03,0x6d,0x18] by decide +kernel]
  rfl

theorem dec28 : decode ((x86Image.drop 28).take (width 28)) = some ⟨.bin .add .q (.reg .r13) (.imm 11), 4⟩ := by
  rw [show ((x86Image.drop 28).take (width 28)) = [0x49,0x83,0xc5,0x0b] by decide +kernel]
  rfl

theorem dec32 : decode ((x86Image.drop 32).take (width 32)) = some ⟨.lea .q .rsi {base := some .r13, disp := 71}, 4⟩ := by
  rw [show ((x86Image.drop 32).take (width 32)) = [0x49,0x8d,0x75,0x47] by decide +kernel]
  rfl

theorem dec36 : decode ((x86Image.drop 36).take (width 36)) = some ⟨.bin .and .q (.reg .rsi) (.imm (-8)), 4⟩ := by
  rw [show ((x86Image.drop 36).take (width 36)) = [0x48,0x83,0xe6,0xf8] by decide +kernel]
  rfl

theorem dec40 : decode ((x86Image.drop 40).take (width 40)) = some ⟨.mov .d (.reg .rdi) (.imm 1), 5⟩ := by
  rw [show ((x86Image.drop 40).take (width 40)) = [0xbf,0x01,0x00,0x00,0x00] by decide +kernel]
  rfl

theorem dec45 : decode ((x86Image.drop 45).take (width 45)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩ := by
  rw [show ((x86Image.drop 45).take (width 45)) = [0x48,0x89,0x7c,0x24,0x30] by decide +kernel]
  rfl

theorem dec50 : decode ((x86Image.drop 50).take (width 50)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rsi), 5⟩ := by
  rw [show ((x86Image.drop 50).take (width 50)) = [0x48,0x89,0x74,0x24,0x38] by decide +kernel]
  rfl

theorem dec55 : decode ((x86Image.drop 55).take (width 55)) = some ⟨.mov .q (.reg .rdi) (.mem {base := some .r14, disp := 8}), 4⟩ := by
  rw [show ((x86Image.drop 55).take (width 55)) = [0x49,0x8b,0x7e,0x08] by decide +kernel]
  rfl

theorem dec59 : decode ((x86Image.drop 59).take (width 59)) = some ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩ := by
  rw [show ((x86Image.drop 59).take (width 59)) = [0x48,0x8d,0x74,0x24,0x30] by decide +kernel]
  rfl

theorem dec64 : decode ((x86Image.drop 64).take (width 64)) = some ⟨.lea .q .rdx {base := some .rsp, disp := 64}, 5⟩ := by
  rw [show ((x86Image.drop 64).take (width 64)) = [0x48,0x8d,0x54,0x24,0x40] by decide +kernel]
  rfl

theorem dec69 : decode ((x86Image.drop 69).take (width 69)) = some ⟨.call (.rel (-54122)), 5⟩ := by
  rw [show ((x86Image.drop 69).take (width 69)) = [0xe8,0x96,0x2c,0xff,0xff] by decide +kernel]
  rfl

theorem dec74 : decode ((x86Image.drop 74).take (width 74)) = some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ := by
  rw [show ((x86Image.drop 74).take (width 74)) = [0x48,0x85,0xc0] by decide +kernel]
  rfl

theorem dec77 : decode ((x86Image.drop 77).take (width 77)) = some ⟨.jcc .ne 278, 6⟩ := by
  rw [show ((x86Image.drop 77).take (width 77)) = [0x0f,0x85,0x16,0x01,0x00,0x00] by decide +kernel]
  rfl

theorem dec83 : decode ((x86Image.drop 83).take (width 83)) = some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 64}), 5⟩ := by
  rw [show ((x86Image.drop 83).take (width 83)) = [0x48,0x8b,0x44,0x24,0x40] by decide +kernel]
  rfl

theorem dec88 : decode ((x86Image.drop 88).take (width 88)) = some ⟨.bin .add .q (.reg .rax) (.mem {base := some .r14, disp := 8}), 4⟩ := by
  rw [show ((x86Image.drop 88).take (width 88)) = [0x49,0x03,0x46,0x08] by decide +kernel]
  rfl

theorem dec92 : decode ((x86Image.drop 92).take (width 92)) = some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩ := by
  rw [show ((x86Image.drop 92).take (width 92)) = [0x48,0x89,0x04,0x24] by decide +kernel]
  rfl

theorem dec96 : decode ((x86Image.drop 96).take (width 96)) = some ⟨.mov .q (.reg .rcx) (.mem {base := some .r12, disp := 16}), 5⟩ := by
  rw [show ((x86Image.drop 96).take (width 96)) = [0x49,0x8b,0x4c,0x24,0x10] by decide +kernel]
  rfl

theorem dec101 : decode ((x86Image.drop 101).take (width 101)) = some ⟨.mov .q (.mem {base := some .rax, disp := 16}) (.reg .rcx), 4⟩ := by
  rw [show ((x86Image.drop 101).take (width 101)) = [0x48,0x89,0x48,0x10] by decide +kernel]
  rfl

theorem dec105 : decode ((x86Image.drop 105).take (width 105)) = some ⟨.lea .q .rdi {base := some .rax, disp := 24}, 4⟩ := by
  rw [show ((x86Image.drop 105).take (width 105)) = [0x48,0x8d,0x78,0x18] by decide +kernel]
  rfl

theorem dec109 : decode ((x86Image.drop 109).take (width 109)) = some ⟨.lea .q .rsi {base := some .r12, disp := 24}, 5⟩ := by
  rw [show ((x86Image.drop 109).take (width 109)) = [0x49,0x8d,0x74,0x24,0x18] by decide +kernel]
  rfl

theorem dec114 : decode ((x86Image.drop 114).take (width 114)) = some ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩ := by
  rw [show ((x86Image.drop 114).take (width 114)) = [0xba,0x20,0x00,0x00,0x00] by decide +kernel]
  rfl

theorem dec119 : decode ((x86Image.drop 119).take (width 119)) = some ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ := by
  rw [show ((x86Image.drop 119).take (width 119)) = [0x48,0x89,0xf9] by decide +kernel]
  rfl

theorem dec122 : decode ((x86Image.drop 122).take (width 122)) = some ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ := by
  rw [show ((x86Image.drop 122).take (width 122)) = [0x48,0x09,0xf1] by decide +kernel]
  rfl

theorem dec125 : decode ((x86Image.drop 125).take (width 125)) = some ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ := by
  rw [show ((x86Image.drop 125).take (width 125)) = [0xf6,0xc1,0x07] by decide +kernel]
  rfl

theorem dec128 : decode ((x86Image.drop 128).take (width 128)) = some ⟨.jcc .ne 36, 2⟩ := by
  rw [show ((x86Image.drop 128).take (width 128)) = [0x75,0x24] by decide +kernel]
  rfl

theorem dec130 : decode ((x86Image.drop 130).take (width 130)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdx), 5⟩ := by
  rw [show ((x86Image.drop 130).take (width 130)) = [0x48,0x89,0x54,0x24,0x20] by decide +kernel]
  rfl

theorem dec135 : decode ((x86Image.drop 135).take (width 135)) = some ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ := by
  rw [show ((x86Image.drop 135).take (width 135)) = [0x48,0x8d,0x0c,0x17] by decide +kernel]
  rfl

theorem dec139 : decode ((x86Image.drop 139).take (width 139)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rcx), 5⟩ := by
  rw [show ((x86Image.drop 139).take (width 139)) = [0x48,0x89,0x4c,0x24,0x28] by decide +kernel]
  rfl

theorem dec144 : decode ((x86Image.drop 144).take (width 144)) = some ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ := by
  rw [show ((x86Image.drop 144).take (width 144)) = [0x48,0x8d,0x54,0x24,0x20] by decide +kernel]
  rfl

theorem dec149 : decode ((x86Image.drop 149).take (width 149)) = some ⟨.call (.rel (-55242)), 5⟩ := by
  rw [show ((x86Image.drop 149).take (width 149)) = [0xe8,0x36,0x28,0xff,0xff] by decide +kernel]
  rfl

theorem dec154 : decode ((x86Image.drop 154).take (width 154)) = some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 5⟩ := by
  rw [show ((x86Image.drop 154).take (width 154)) = [0x48,0x8b,0x54,0x24,0x20] by decide +kernel]
  rfl

theorem dec159 : decode ((x86Image.drop 159).take (width 159)) = some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ := by
  rw [show ((x86Image.drop 159).take (width 159)) = [0x48,0x8b,0x44,0x24,0x28] by decide +kernel]
  rfl

theorem dec164 : decode ((x86Image.drop 164).take (width 164)) = some ⟨.jmp (.rel 8), 2⟩ := by
  rw [show ((x86Image.drop 164).take (width 164)) = [0xeb,0x08] by decide +kernel]
  rfl

theorem dec166 : decode ((x86Image.drop 166).take (width 166)) = some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ := by
  rw [show ((x86Image.drop 166).take (width 166)) = [0x48,0x89,0xd1] by decide +kernel]
  rfl

theorem dec169 : decode ((x86Image.drop 169).take (width 169)) = some ⟨.repstrop .rep .movs .b, 2⟩ := by
  rw [show ((x86Image.drop 169).take (width 169)) = [0xf3,0xa4] by decide +kernel]
  rfl

theorem dec171 : decode ((x86Image.drop 171).take (width 171)) = some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ := by
  rw [show ((x86Image.drop 171).take (width 171)) = [0x48,0x89,0xf8] by decide +kernel]
  rfl

theorem dec174 : decode ((x86Image.drop 174).take (width 174)) = some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩ := by
  rw [show ((x86Image.drop 174).take (width 174)) = [0x48,0x8b,0x04,0x24] by decide +kernel]
  rfl

theorem dec178 : decode ((x86Image.drop 178).take (width 178)) = some ⟨.mov .q (.mem {base := some .rax, disp := 56}) (.reg .r13), 4⟩ := by
  rw [show ((x86Image.drop 178).take (width 178)) = [0x4c,0x89,0x68,0x38] by decide +kernel]
  rfl

theorem dec182 : decode ((x86Image.drop 182).take (width 182)) = some ⟨.lea .q .rdi {base := some .rax, disp := 64}, 4⟩ := by
  rw [show ((x86Image.drop 182).take (width 182)) = [0x48,0x8d,0x78,0x40] by decide +kernel]
  rfl

theorem dec186 : decode ((x86Image.drop 186).take (width 186)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rdi), 5⟩ := by
  rw [show ((x86Image.drop 186).take (width 186)) = [0x48,0x89,0x7c,0x24,0x08] by decide +kernel]
  rfl

theorem dec191 : decode ((x86Image.drop 191).take (width 191)) = some ⟨.mov .d (.reg .rsi) (.imm 1), 5⟩ := by
  rw [show ((x86Image.drop 191).take (width 191)) = [0xbe,0x01,0x00,0x00,0x00] by decide +kernel]
  rfl

theorem dec196 : decode ((x86Image.drop 196).take (width 196)) = some ⟨.call (.rel (-54697)), 5⟩ := by
  rw [show ((x86Image.drop 196).take (width 196)) = [0xe8,0x57,0x2a,0xff,0xff] by decide +kernel]
  rfl

theorem dec201 : decode ((x86Image.drop 201).take (width 201)) = some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩ := by
  rw [show ((x86Image.drop 201).take (width 201)) = [0x48,0x8b,0x44,0x24,0x08] by decide +kernel]
  rfl

theorem dec206 : decode ((x86Image.drop 206).take (width 206)) = some ⟨.bin .or .b (.mem {base := some .rax}) (.imm (-128)), 3⟩ := by
  rw [show ((x86Image.drop 206).take (width 206)) = [0x80,0x08,0x80] by decide +kernel]
  rfl

theorem dec209 : decode ((x86Image.drop 209).take (width 209)) = some ⟨.mov .d (.mem {base := some .rax, disp := 1}) (.imm 0), 7⟩ := by
  rw [show ((x86Image.drop 209).take (width 209)) = [0xc7,0x40,0x01,0x00,0x00,0x00,0x00] by decide +kernel]
  rfl

theorem dec216 : decode ((x86Image.drop 216).take (width 216)) = some ⟨.mov .q (.reg .rdx) (.mem {base := some .rbp, disp := 24}), 4⟩ := by
  rw [show ((x86Image.drop 216).take (width 216)) = [0x48,0x8b,0x55,0x18] by decide +kernel]
  rfl

theorem dec220 : decode ((x86Image.drop 220).take (width 220)) = some ⟨.mov .b (.mem {base := some .rax, disp := 5}) (.reg .rdx), 3⟩ := by
  rw [show ((x86Image.drop 220).take (width 220)) = [0x88,0x50,0x05] by decide +kernel]
  rfl

theorem dec223 : decode ((x86Image.drop 223).take (width 223)) = some ⟨.lea .q .rdi {base := some .rax, disp := 6}, 4⟩ := by
  rw [show ((x86Image.drop 223).take (width 223)) = [0x48,0x8d,0x78,0x06] by decide +kernel]
  rfl

theorem dec227 : decode ((x86Image.drop 227).take (width 227)) = some ⟨.mov .q (.reg .rsi) (.mem {base := some .rbp, disp := 16}), 4⟩ := by
  rw [show ((x86Image.drop 227).take (width 227)) = [0x48,0x8b,0x75,0x10] by decide +kernel]
  rfl

theorem dec231 : decode ((x86Image.drop 231).take (width 231)) = some ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ := by
  rw [show ((x86Image.drop 231).take (width 231)) = [0x48,0x89,0xf9] by decide +kernel]
  rfl

theorem dec234 : decode ((x86Image.drop 234).take (width 234)) = some ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ := by
  rw [show ((x86Image.drop 234).take (width 234)) = [0x48,0x09,0xf1] by decide +kernel]
  rfl

theorem dec237 : decode ((x86Image.drop 237).take (width 237)) = some ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ := by
  rw [show ((x86Image.drop 237).take (width 237)) = [0xf6,0xc1,0x07] by decide +kernel]
  rfl

theorem dec240 : decode ((x86Image.drop 240).take (width 240)) = some ⟨.jcc .ne 36, 2⟩ := by
  rw [show ((x86Image.drop 240).take (width 240)) = [0x75,0x24] by decide +kernel]
  rfl

theorem dec242 : decode ((x86Image.drop 242).take (width 242)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdx), 5⟩ := by
  rw [show ((x86Image.drop 242).take (width 242)) = [0x48,0x89,0x54,0x24,0x20] by decide +kernel]
  rfl

theorem dec247 : decode ((x86Image.drop 247).take (width 247)) = some ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ := by
  rw [show ((x86Image.drop 247).take (width 247)) = [0x48,0x8d,0x0c,0x17] by decide +kernel]
  rfl

theorem dec251 : decode ((x86Image.drop 251).take (width 251)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rcx), 5⟩ := by
  rw [show ((x86Image.drop 251).take (width 251)) = [0x48,0x89,0x4c,0x24,0x28] by decide +kernel]
  rfl

theorem dec256 : decode ((x86Image.drop 256).take (width 256)) = some ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ := by
  rw [show ((x86Image.drop 256).take (width 256)) = [0x48,0x8d,0x54,0x24,0x20] by decide +kernel]
  rfl

theorem dec261 : decode ((x86Image.drop 261).take (width 261)) = some ⟨.call (.rel (-55354)), 5⟩ := by
  rw [show ((x86Image.drop 261).take (width 261)) = [0xe8,0xc6,0x27,0xff,0xff] by decide +kernel]
  rfl

theorem dec266 : decode ((x86Image.drop 266).take (width 266)) = some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 5⟩ := by
  rw [show ((x86Image.drop 266).take (width 266)) = [0x48,0x8b,0x54,0x24,0x20] by decide +kernel]
  rfl

theorem dec271 : decode ((x86Image.drop 271).take (width 271)) = some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ := by
  rw [show ((x86Image.drop 271).take (width 271)) = [0x48,0x8b,0x44,0x24,0x28] by decide +kernel]
  rfl

theorem dec276 : decode ((x86Image.drop 276).take (width 276)) = some ⟨.jmp (.rel 8), 2⟩ := by
  rw [show ((x86Image.drop 276).take (width 276)) = [0xeb,0x08] by decide +kernel]
  rfl

theorem dec278 : decode ((x86Image.drop 278).take (width 278)) = some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ := by
  rw [show ((x86Image.drop 278).take (width 278)) = [0x48,0x89,0xd1] by decide +kernel]
  rfl

theorem dec281 : decode ((x86Image.drop 281).take (width 281)) = some ⟨.repstrop .rep .movs .b, 2⟩ := by
  rw [show ((x86Image.drop 281).take (width 281)) = [0xf3,0xa4] by decide +kernel]
  rfl

theorem dec283 : decode ((x86Image.drop 283).take (width 283)) = some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ := by
  rw [show ((x86Image.drop 283).take (width 283)) = [0x48,0x89,0xf8] by decide +kernel]
  rfl

theorem dec286 : decode ((x86Image.drop 286).take (width 286)) = some ⟨.mov .q (.reg .rdx) (.mem {base := some .rbp, disp := 8}), 4⟩ := by
  rw [show ((x86Image.drop 286).take (width 286)) = [0x48,0x8b,0x55,0x08] by decide +kernel]
  rfl

theorem dec290 : decode ((x86Image.drop 290).take (width 290)) = some ⟨.mov .b (.mem {base := some .rax}) (.reg .rdx), 2⟩ := by
  rw [show ((x86Image.drop 290).take (width 290)) = [0x88,0x10] by decide +kernel]
  rfl

theorem dec292 : decode ((x86Image.drop 292).take (width 292)) = some ⟨.lea .q .rdi {base := some .rax, disp := 1}, 4⟩ := by
  rw [show ((x86Image.drop 292).take (width 292)) = [0x48,0x8d,0x78,0x01] by decide +kernel]
  rfl

theorem dec296 : decode ((x86Image.drop 296).take (width 296)) = some ⟨.mov .q (.reg .rsi) (.mem {base := some .rbp}), 4⟩ := by
  rw [show ((x86Image.drop 296).take (width 296)) = [0x48,0x8b,0x75,0x00] by decide +kernel]
  rfl

theorem dec300 : decode ((x86Image.drop 300).take (width 300)) = some ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ := by
  rw [show ((x86Image.drop 300).take (width 300)) = [0x48,0x89,0xf9] by decide +kernel]
  rfl

theorem dec303 : decode ((x86Image.drop 303).take (width 303)) = some ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ := by
  rw [show ((x86Image.drop 303).take (width 303)) = [0x48,0x09,0xf1] by decide +kernel]
  rfl

theorem dec306 : decode ((x86Image.drop 306).take (width 306)) = some ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ := by
  rw [show ((x86Image.drop 306).take (width 306)) = [0xf6,0xc1,0x07] by decide +kernel]
  rfl

theorem dec309 : decode ((x86Image.drop 309).take (width 309)) = some ⟨.jcc .ne 36, 2⟩ := by
  rw [show ((x86Image.drop 309).take (width 309)) = [0x75,0x24] by decide +kernel]
  rfl

theorem dec311 : decode ((x86Image.drop 311).take (width 311)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdx), 5⟩ := by
  rw [show ((x86Image.drop 311).take (width 311)) = [0x48,0x89,0x54,0x24,0x20] by decide +kernel]
  rfl

theorem dec316 : decode ((x86Image.drop 316).take (width 316)) = some ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ := by
  rw [show ((x86Image.drop 316).take (width 316)) = [0x48,0x8d,0x0c,0x17] by decide +kernel]
  rfl

theorem dec320 : decode ((x86Image.drop 320).take (width 320)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rcx), 5⟩ := by
  rw [show ((x86Image.drop 320).take (width 320)) = [0x48,0x89,0x4c,0x24,0x28] by decide +kernel]
  rfl

theorem dec325 : decode ((x86Image.drop 325).take (width 325)) = some ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ := by
  rw [show ((x86Image.drop 325).take (width 325)) = [0x48,0x8d,0x54,0x24,0x20] by decide +kernel]
  rfl

theorem dec330 : decode ((x86Image.drop 330).take (width 330)) = some ⟨.call (.rel (-55423)), 5⟩ := by
  rw [show ((x86Image.drop 330).take (width 330)) = [0xe8,0x81,0x27,0xff,0xff] by decide +kernel]
  rfl

theorem dec335 : decode ((x86Image.drop 335).take (width 335)) = some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 5⟩ := by
  rw [show ((x86Image.drop 335).take (width 335)) = [0x48,0x8b,0x54,0x24,0x20] by decide +kernel]
  rfl

theorem dec340 : decode ((x86Image.drop 340).take (width 340)) = some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ := by
  rw [show ((x86Image.drop 340).take (width 340)) = [0x48,0x8b,0x44,0x24,0x28] by decide +kernel]
  rfl

theorem dec345 : decode ((x86Image.drop 345).take (width 345)) = some ⟨.jmp (.rel 8), 2⟩ := by
  rw [show ((x86Image.drop 345).take (width 345)) = [0xeb,0x08] by decide +kernel]
  rfl

theorem dec347 : decode ((x86Image.drop 347).take (width 347)) = some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ := by
  rw [show ((x86Image.drop 347).take (width 347)) = [0x48,0x89,0xd1] by decide +kernel]
  rfl

theorem dec350 : decode ((x86Image.drop 350).take (width 350)) = some ⟨.repstrop .rep .movs .b, 2⟩ := by
  rw [show ((x86Image.drop 350).take (width 350)) = [0xf3,0xa4] by decide +kernel]
  rfl

theorem dec352 : decode ((x86Image.drop 352).take (width 352)) = some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ := by
  rw [show ((x86Image.drop 352).take (width 352)) = [0x48,0x89,0xf8] by decide +kernel]
  rfl

theorem dec355 : decode ((x86Image.drop 355).take (width 355)) = some ⟨.mov .d (.mem {base := some .rax}) (.imm 16777216), 6⟩ := by
  rw [show ((x86Image.drop 355).take (width 355)) = [0xc7,0x00,0x00,0x00,0x00,0x01] by decide +kernel]
  rfl

theorem dec361 : decode ((x86Image.drop 361).take (width 361)) = some ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩ := by
  rw [show ((x86Image.drop 361).take (width 361)) = [0x48,0x83,0xc4,0x58] by decide +kernel]
  rfl

theorem dec365 : decode ((x86Image.drop 365).take (width 365)) = some ⟨.pop .q (.reg .r15), 2⟩ := by
  rw [show ((x86Image.drop 365).take (width 365)) = [0x41,0x5f] by decide +kernel]
  rfl

theorem dec367 : decode ((x86Image.drop 367).take (width 367)) = some ⟨.pop .q (.reg .r14), 2⟩ := by
  rw [show ((x86Image.drop 367).take (width 367)) = [0x41,0x5e] by decide +kernel]
  rfl

theorem dec369 : decode ((x86Image.drop 369).take (width 369)) = some ⟨.pop .q (.reg .r13), 2⟩ := by
  rw [show ((x86Image.drop 369).take (width 369)) = [0x41,0x5d] by decide +kernel]
  rfl

theorem dec371 : decode ((x86Image.drop 371).take (width 371)) = some ⟨.pop .q (.reg .r12), 2⟩ := by
  rw [show ((x86Image.drop 371).take (width 371)) = [0x41,0x5c] by decide +kernel]
  rfl

theorem dec373 : decode ((x86Image.drop 373).take (width 373)) = some ⟨.pop .q (.reg .rbp), 1⟩ := by
  rw [show ((x86Image.drop 373).take (width 373)) = [0x5d] by decide +kernel]
  rfl

theorem dec374 : decode ((x86Image.drop 374).take (width 374)) = some ⟨.pop .q (.reg .rbx), 1⟩ := by
  rw [show ((x86Image.drop 374).take (width 374)) = [0x5b] by decide +kernel]
  rfl

theorem dec375 : decode ((x86Image.drop 375).take (width 375)) = some ⟨.ret, 1⟩ := by
  rw [show ((x86Image.drop 375).take (width 375)) = [0xc3] by decide +kernel]
  rfl

end Quic.SendVN.X86_64
