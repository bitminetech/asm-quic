import Expected.QuicInitialDeriveX86Program

namespace Quic.InitialDerive.X86_64
open X86 Quic.InitialDerive.Registered
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

theorem dec0 (win : Bool) : decode (((x86Image win).drop 0).take (width 0)) =
    some ⟨.push .q (.reg .rbx), 1⟩ := by
  rw [show (((x86Image win).drop 0).take (width 0)) = [0x53] by cases win <;> decide +kernel]
  rfl

theorem dec1 (win : Bool) : decode (((x86Image win).drop 1).take (width 1)) =
    some ⟨.push .q (.reg .rbp), 1⟩ := by
  rw [show (((x86Image win).drop 1).take (width 1)) = [0x55] by cases win <;> decide +kernel]
  rfl

theorem dec2 (win : Bool) : decode (((x86Image win).drop 2).take (width 2)) =
    some ⟨.push .q (.reg .r12), 2⟩ := by
  rw [show (((x86Image win).drop 2).take (width 2)) = [0x41,0x54] by cases win <;> decide +kernel]
  rfl

theorem dec4 (win : Bool) : decode (((x86Image win).drop 4).take (width 4)) =
    some ⟨.push .q (.reg .r13), 2⟩ := by
  rw [show (((x86Image win).drop 4).take (width 4)) = [0x41,0x55] by cases win <;> decide +kernel]
  rfl

theorem dec6 (win : Bool) : decode (((x86Image win).drop 6).take (width 6)) =
    some ⟨.push .q (.reg .r14), 2⟩ := by
  rw [show (((x86Image win).drop 6).take (width 6)) = [0x41,0x56] by cases win <;> decide +kernel]
  rfl

theorem dec8 (win : Bool) : decode (((x86Image win).drop 8).take (width 8)) =
    some ⟨.push .q (.reg .r15), 2⟩ := by
  rw [show (((x86Image win).drop 8).take (width 8)) = [0x41,0x57] by cases win <;> decide +kernel]
  rfl

theorem dec10 (win : Bool) : decode (((x86Image win).drop 10).take (width 10)) =
    some ⟨.bin .sub .q (.reg .rsp) (.imm 344), 7⟩ := by
  rw [show (((x86Image win).drop 10).take (width 10)) = [0x48,0x81,0xec,0x58,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec17 (win : Bool) : decode (((x86Image win).drop 17).take (width 17)) =
    some ⟨.mov .q (.reg .rbp) (.reg .rdi), 3⟩ := by
  rw [show (((x86Image win).drop 17).take (width 17)) = [0x48,0x89,0xfd] by cases win <;> decide +kernel]
  rfl

theorem dec20 (win : Bool) : decode (((x86Image win).drop 20).take (width 20)) =
    some ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩ := by
  rw [show (((x86Image win).drop 20).take (width 20)) = [0x48,0x89,0xf3] by cases win <;> decide +kernel]
  rfl

theorem dec23 (win : Bool) : decode (((x86Image win).drop 23).take (width 23)) =
    some ⟨.mov .q (.reg .r12) (.mem {base := some .rbx}), 3⟩ := by
  rw [show (((x86Image win).drop 23).take (width 23)) = [0x4c,0x8b,0x23] by cases win <;> decide +kernel]
  rfl

theorem dec26 (win : Bool) : decode (((x86Image win).drop 26).take (width 26)) =
    some ⟨.mov .d (.reg .rax) (.imm 20), 5⟩ := by
  rw [show (((x86Image win).drop 26).take (width 26)) = [0xb8,0x14,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec31 (win : Bool) : decode (((x86Image win).drop 31).take (width 31)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax), 5⟩ := by
  rw [show (((x86Image win).drop 31).take (width 31)) = [0x48,0x89,0x44,0x24,0x30] by cases win <;> decide +kernel]
  rfl

theorem dec36 (win : Bool) : decode (((x86Image win).drop 36).take (width 36)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 48), 9⟩ := by
  rw [show (((x86Image win).drop 36).take (width 36)) = [0x48,0xc7,0x44,0x24,0x20,0x30,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec45 (win : Bool) : decode (((x86Image win).drop 45).take (width 45)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 24), 9⟩ := by
  rw [show (((x86Image win).drop 45).take (width 45)) = [0x48,0xc7,0x44,0x24,0x28,0x18,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec54 (win : Bool) : decode (((x86Image win).drop 54).take (width 54)) =
    some ⟨.lea .q .rdi {base := some .rsp, disp := 56}, 5⟩ := by
  rw [show (((x86Image win).drop 54).take (width 54)) = [0x48,0x8d,0x7c,0x24,0x38] by cases win <;> decide +kernel]
  rfl

theorem dec59 (win : Bool) : decode (((x86Image win).drop 59).take (width 59)) =
    some ⟨.lea .q .rsi {ripRel := true, disp := 3886}, 7⟩ := by
  rw [show (((x86Image win).drop 59).take (width 59)) = [0x48,0x8d,0x35,0x2e,0x0f,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec66 (win : Bool) : decode (((x86Image win).drop 66).take (width 66)) =
    some ⟨.mov .d (.reg .rdx) (.imm 20), 5⟩ := by
  rw [show (((x86Image win).drop 66).take (width 66)) = [0xba,0x14,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec71 (win : Bool) : decode (((x86Image win).drop 71).take (width 71)) =
    some ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ := by
  rw [show (((x86Image win).drop 71).take (width 71)) = [0x48,0x89,0xf9] by cases win <;> decide +kernel]
  rfl

theorem dec74 (win : Bool) : decode (((x86Image win).drop 74).take (width 74)) =
    some ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ := by
  rw [show (((x86Image win).drop 74).take (width 74)) = [0x48,0x09,0xf1] by cases win <;> decide +kernel]
  rfl

theorem dec77 (win : Bool) : decode (((x86Image win).drop 77).take (width 77)) =
    some ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ := by
  rw [show (((x86Image win).drop 77).take (width 77)) = [0xf6,0xc1,0x07] by cases win <;> decide +kernel]
  rfl

theorem dec80 (win : Bool) : decode (((x86Image win).drop 80).take (width 80)) =
    some ⟨.jcc .ne 51, 2⟩ := by
  rw [show (((x86Image win).drop 80).take (width 80)) = [0x75,0x33] by cases win <;> decide +kernel]
  rfl

theorem dec82 (win : Bool) : decode (((x86Image win).drop 82).take (width 82)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 320}) (.reg .rdx), 8⟩ := by
  rw [show (((x86Image win).drop 82).take (width 82)) = [0x48,0x89,0x94,0x24,0x40,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec90 (win : Bool) : decode (((x86Image win).drop 90).take (width 90)) =
    some ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ := by
  rw [show (((x86Image win).drop 90).take (width 90)) = [0x48,0x8d,0x0c,0x17] by cases win <;> decide +kernel]
  rfl

theorem dec94 (win : Bool) : decode (((x86Image win).drop 94).take (width 94)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 328}) (.reg .rcx), 8⟩ := by
  rw [show (((x86Image win).drop 94).take (width 94)) = [0x48,0x89,0x8c,0x24,0x48,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec102 (win : Bool) : decode (((x86Image win).drop 102).take (width 102)) =
    some ⟨.lea .q .rdx {base := some .rsp, disp := 320}, 8⟩ := by
  rw [show (((x86Image win).drop 102).take (width 102)) = [0x48,0x8d,0x94,0x24,0x40,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec110 (win : Bool) : decode (((x86Image win).drop 110).take (width 110)) =
    some ⟨.call (.rel (-3123)), 5⟩ := by
  rw [show (((x86Image win).drop 110).take (width 110)) = [0xe8,0xcd,0xf3,0xff,0xff] by cases win <;> decide +kernel]
  rfl

theorem dec115 (win : Bool) : decode (((x86Image win).drop 115).take (width 115)) =
    some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 320}), 8⟩ := by
  rw [show (((x86Image win).drop 115).take (width 115)) = [0x48,0x8b,0x94,0x24,0x40,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec123 (win : Bool) : decode (((x86Image win).drop 123).take (width 123)) =
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 328}), 8⟩ := by
  rw [show (((x86Image win).drop 123).take (width 123)) = [0x48,0x8b,0x84,0x24,0x48,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec131 (win : Bool) : decode (((x86Image win).drop 131).take (width 131)) =
    some ⟨.jmp (.rel 8), 2⟩ := by
  rw [show (((x86Image win).drop 131).take (width 131)) = [0xeb,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec133 (win : Bool) : decode (((x86Image win).drop 133).take (width 133)) =
    some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ := by
  rw [show (((x86Image win).drop 133).take (width 133)) = [0x48,0x89,0xd1] by cases win <;> decide +kernel]
  rfl

theorem dec136 (win : Bool) : decode (((x86Image win).drop 136).take (width 136)) =
    some ⟨.repstrop .rep .movs .b, 2⟩ := by
  rw [show (((x86Image win).drop 136).take (width 136)) = [0xf3,0xa4] by cases win <;> decide +kernel]
  rfl

theorem dec138 (win : Bool) : decode (((x86Image win).drop 138).take (width 138)) =
    some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ := by
  rw [show (((x86Image win).drop 138).take (width 138)) = [0x48,0x89,0xf8] by cases win <;> decide +kernel]
  rfl

theorem dec141 (win : Bool) : decode (((x86Image win).drop 141).take (width 141)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .r12), 5⟩ := by
  rw [show (((x86Image win).drop 141).take (width 141)) = [0x4c,0x89,0x64,0x24,0x60] by cases win <;> decide +kernel]
  rfl

theorem dec146 (win : Bool) : decode (((x86Image win).drop 146).take (width 146)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.imm 48), 9⟩ := by
  rw [show (((x86Image win).drop 146).take (width 146)) = [0x48,0xc7,0x44,0x24,0x50,0x30,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec155 (win : Bool) : decode (((x86Image win).drop 155).take (width 155)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.imm 24), 9⟩ := by
  rw [show (((x86Image win).drop 155).take (width 155)) = [0x48,0xc7,0x44,0x24,0x58,0x18,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec164 (win : Bool) : decode (((x86Image win).drop 164).take (width 164)) =
    some ⟨.lea .q .rdi {base := some .rsp, disp := 104}, 5⟩ := by
  rw [show (((x86Image win).drop 164).take (width 164)) = [0x48,0x8d,0x7c,0x24,0x68] by cases win <;> decide +kernel]
  rfl

theorem dec169 (win : Bool) : decode (((x86Image win).drop 169).take (width 169)) =
    some ⟨.lea .q .rsi {base := some .rbx, disp := 8}, 4⟩ := by
  rw [show (((x86Image win).drop 169).take (width 169)) = [0x48,0x8d,0x73,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec173 (win : Bool) : decode (((x86Image win).drop 173).take (width 173)) =
    some ⟨.mov .q (.reg .rdx) (.reg .r12), 3⟩ := by
  rw [show (((x86Image win).drop 173).take (width 173)) = [0x4c,0x89,0xe2] by cases win <;> decide +kernel]
  rfl

theorem dec176 (win : Bool) : decode (((x86Image win).drop 176).take (width 176)) =
    some ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ := by
  rw [show (((x86Image win).drop 176).take (width 176)) = [0x48,0x89,0xf9] by cases win <;> decide +kernel]
  rfl

theorem dec179 (win : Bool) : decode (((x86Image win).drop 179).take (width 179)) =
    some ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ := by
  rw [show (((x86Image win).drop 179).take (width 179)) = [0x48,0x09,0xf1] by cases win <;> decide +kernel]
  rfl

theorem dec182 (win : Bool) : decode (((x86Image win).drop 182).take (width 182)) =
    some ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ := by
  rw [show (((x86Image win).drop 182).take (width 182)) = [0xf6,0xc1,0x07] by cases win <;> decide +kernel]
  rfl

theorem dec185 (win : Bool) : decode (((x86Image win).drop 185).take (width 185)) =
    some ⟨.jcc .ne 51, 2⟩ := by
  rw [show (((x86Image win).drop 185).take (width 185)) = [0x75,0x33] by cases win <;> decide +kernel]
  rfl

theorem dec187 (win : Bool) : decode (((x86Image win).drop 187).take (width 187)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 320}) (.reg .rdx), 8⟩ := by
  rw [show (((x86Image win).drop 187).take (width 187)) = [0x48,0x89,0x94,0x24,0x40,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec195 (win : Bool) : decode (((x86Image win).drop 195).take (width 195)) =
    some ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ := by
  rw [show (((x86Image win).drop 195).take (width 195)) = [0x48,0x8d,0x0c,0x17] by cases win <;> decide +kernel]
  rfl

theorem dec199 (win : Bool) : decode (((x86Image win).drop 199).take (width 199)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 328}) (.reg .rcx), 8⟩ := by
  rw [show (((x86Image win).drop 199).take (width 199)) = [0x48,0x89,0x8c,0x24,0x48,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec207 (win : Bool) : decode (((x86Image win).drop 207).take (width 207)) =
    some ⟨.lea .q .rdx {base := some .rsp, disp := 320}, 8⟩ := by
  rw [show (((x86Image win).drop 207).take (width 207)) = [0x48,0x8d,0x94,0x24,0x40,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec215 (win : Bool) : decode (((x86Image win).drop 215).take (width 215)) =
    some ⟨.call (.rel (-3228)), 5⟩ := by
  rw [show (((x86Image win).drop 215).take (width 215)) = [0xe8,0x64,0xf3,0xff,0xff] by cases win <;> decide +kernel]
  rfl

theorem dec220 (win : Bool) : decode (((x86Image win).drop 220).take (width 220)) =
    some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 320}), 8⟩ := by
  rw [show (((x86Image win).drop 220).take (width 220)) = [0x48,0x8b,0x94,0x24,0x40,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec228 (win : Bool) : decode (((x86Image win).drop 228).take (width 228)) =
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 328}), 8⟩ := by
  rw [show (((x86Image win).drop 228).take (width 228)) = [0x48,0x8b,0x84,0x24,0x48,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec236 (win : Bool) : decode (((x86Image win).drop 236).take (width 236)) =
    some ⟨.jmp (.rel 8), 2⟩ := by
  rw [show (((x86Image win).drop 236).take (width 236)) = [0xeb,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec238 (win : Bool) : decode (((x86Image win).drop 238).take (width 238)) =
    some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ := by
  rw [show (((x86Image win).drop 238).take (width 238)) = [0x48,0x89,0xd1] by cases win <;> decide +kernel]
  rfl

theorem dec241 (win : Bool) : decode (((x86Image win).drop 241).take (width 241)) =
    some ⟨.repstrop .rep .movs .b, 2⟩ := by
  rw [show (((x86Image win).drop 241).take (width 241)) = [0xf3,0xa4] by cases win <;> decide +kernel]
  rfl

theorem dec243 (win : Bool) : decode (((x86Image win).drop 243).take (width 243)) =
    some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ := by
  rw [show (((x86Image win).drop 243).take (width 243)) = [0x48,0x89,0xf8] by cases win <;> decide +kernel]
  rfl

theorem dec246 (win : Bool) : decode (((x86Image win).drop 246).take (width 246)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 192}) (.imm 128), 12⟩ := by
  rw [show (((x86Image win).drop 246).take (width 246)) = [0x48,0xc7,0x84,0x24,0xc0,0x00,0x00,0x00,0x80,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec258 (win : Bool) : decode (((x86Image win).drop 258).take (width 258)) =
    some ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩ := by
  rw [show (((x86Image win).drop 258).take (width 258)) = [0x48,0x8d,0x7c,0x24,0x20] by cases win <;> decide +kernel]
  rfl

theorem dec263 (win : Bool) : decode (((x86Image win).drop 263).take (width 263)) =
    some ⟨.lea .q .rsi {base := some .rsp, disp := 80}, 5⟩ := by
  rw [show (((x86Image win).drop 263).take (width 263)) = [0x48,0x8d,0x74,0x24,0x50] by cases win <;> decide +kernel]
  rfl

theorem dec268 (win : Bool) : decode (((x86Image win).drop 268).take (width 268)) =
    some ⟨.lea .q .rdx {base := some .rsp, disp := 192}, 8⟩ := by
  rw [show (((x86Image win).drop 268).take (width 268)) = [0x48,0x8d,0x94,0x24,0xc0,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec276 (win : Bool) : decode (((x86Image win).drop 276).take (width 276)) =
    some ⟨.lea .q .rcx {base := some .rsp, disp := 128}, 8⟩ := by
  rw [show (((x86Image win).drop 276).take (width 276)) = [0x48,0x8d,0x8c,0x24,0x80,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec284 (win : Bool) : decode (((x86Image win).drop 284).take (width 284)) =
    some (if win then ⟨.call (.rel (-42897)), 5⟩ else ⟨.call (.rel 74895), 5⟩) := by
  cases win <;> rfl

theorem dec289 (win : Bool) : decode (((x86Image win).drop 289).take (width 289)) =
    some ⟨.lea .q .rdi {base := some .rsp, disp := 128}, 8⟩ := by
  rw [show (((x86Image win).drop 289).take (width 289)) = [0x48,0x8d,0xbc,0x24,0x80,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec297 (win : Bool) : decode (((x86Image win).drop 297).take (width 297)) =
    some ⟨.lea .q .rsi {ripRel := true, disp := 3668}, 7⟩ := by
  rw [show (((x86Image win).drop 297).take (width 297)) = [0x48,0x8d,0x35,0x54,0x0e,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec304 (win : Bool) : decode (((x86Image win).drop 304).take (width 304)) =
    some ⟨.mov .d (.reg .rdx) (.imm 9), 5⟩ := by
  rw [show (((x86Image win).drop 304).take (width 304)) = [0xba,0x09,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec309 (win : Bool) : decode (((x86Image win).drop 309).take (width 309)) =
    some ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ := by
  rw [show (((x86Image win).drop 309).take (width 309)) = [0x31,0xc9] by cases win <;> decide +kernel]
  rfl

theorem dec311 (win : Bool) : decode (((x86Image win).drop 311).take (width 311)) =
    some ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩ := by
  rw [show (((x86Image win).drop 311).take (width 311)) = [0x45,0x31,0xc0] by cases win <;> decide +kernel]
  rfl

theorem dec314 (win : Bool) : decode (((x86Image win).drop 314).take (width 314)) =
    some ⟨.mov .d (.reg .r9) (.imm 32), 6⟩ := by
  rw [show (((x86Image win).drop 314).take (width 314)) = [0x41,0xb9,0x20,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec320 (win : Bool) : decode (((x86Image win).drop 320).take (width 320)) =
    some ⟨.lea .q .r10 {base := some .rsp, disp := 160}, 8⟩ := by
  rw [show (((x86Image win).drop 320).take (width 320)) = [0x4c,0x8d,0x94,0x24,0xa0,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec328 (win : Bool) : decode (((x86Image win).drop 328).take (width 328)) =
    some ⟨.call (.rel (-1117)), 5⟩ := by
  rw [show (((x86Image win).drop 328).take (width 328)) = [0xe8,0xa3,0xfb,0xff,0xff] by cases win <;> decide +kernel]
  rfl

theorem dec333 (win : Bool) : decode (((x86Image win).drop 333).take (width 333)) =
    some ⟨.lea .q .rdi {base := some .rsp, disp := 160}, 8⟩ := by
  rw [show (((x86Image win).drop 333).take (width 333)) = [0x48,0x8d,0xbc,0x24,0xa0,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec341 (win : Bool) : decode (((x86Image win).drop 341).take (width 341)) =
    some ⟨.lea .q .rsi {base := some .rbp}, 4⟩ := by
  rw [show (((x86Image win).drop 341).take (width 341)) = [0x48,0x8d,0x75,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec345 (win : Bool) : decode (((x86Image win).drop 345).take (width 345)) =
    some ⟨.call (.rel (-590)), 5⟩ := by
  rw [show (((x86Image win).drop 345).take (width 345)) = [0xe8,0xb2,0xfd,0xff,0xff] by cases win <;> decide +kernel]
  rfl

theorem dec350 (win : Bool) : decode (((x86Image win).drop 350).take (width 350)) =
    some ⟨.lea .q .rdi {base := some .rsp, disp := 128}, 8⟩ := by
  rw [show (((x86Image win).drop 350).take (width 350)) = [0x48,0x8d,0xbc,0x24,0x80,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec358 (win : Bool) : decode (((x86Image win).drop 358).take (width 358)) =
    some ⟨.lea .q .rsi {ripRel := true, disp := 3616}, 7⟩ := by
  rw [show (((x86Image win).drop 358).take (width 358)) = [0x48,0x8d,0x35,0x20,0x0e,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec365 (win : Bool) : decode (((x86Image win).drop 365).take (width 365)) =
    some ⟨.mov .d (.reg .rdx) (.imm 9), 5⟩ := by
  rw [show (((x86Image win).drop 365).take (width 365)) = [0xba,0x09,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec370 (win : Bool) : decode (((x86Image win).drop 370).take (width 370)) =
    some ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ := by
  rw [show (((x86Image win).drop 370).take (width 370)) = [0x31,0xc9] by cases win <;> decide +kernel]
  rfl

theorem dec372 (win : Bool) : decode (((x86Image win).drop 372).take (width 372)) =
    some ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩ := by
  rw [show (((x86Image win).drop 372).take (width 372)) = [0x45,0x31,0xc0] by cases win <;> decide +kernel]
  rfl

theorem dec375 (win : Bool) : decode (((x86Image win).drop 375).take (width 375)) =
    some ⟨.mov .d (.reg .r9) (.imm 32), 6⟩ := by
  rw [show (((x86Image win).drop 375).take (width 375)) = [0x41,0xb9,0x20,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec381 (win : Bool) : decode (((x86Image win).drop 381).take (width 381)) =
    some ⟨.lea .q .r10 {base := some .rsp, disp := 160}, 8⟩ := by
  rw [show (((x86Image win).drop 381).take (width 381)) = [0x4c,0x8d,0x94,0x24,0xa0,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec389 (win : Bool) : decode (((x86Image win).drop 389).take (width 389)) =
    some ⟨.call (.rel (-1178)), 5⟩ := by
  rw [show (((x86Image win).drop 389).take (width 389)) = [0xe8,0x66,0xfb,0xff,0xff] by cases win <;> decide +kernel]
  rfl

theorem dec394 (win : Bool) : decode (((x86Image win).drop 394).take (width 394)) =
    some ⟨.lea .q .rdi {base := some .rsp, disp := 160}, 8⟩ := by
  rw [show (((x86Image win).drop 394).take (width 394)) = [0x48,0x8d,0xbc,0x24,0xa0,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec402 (win : Bool) : decode (((x86Image win).drop 402).take (width 402)) =
    some ⟨.lea .q .rsi {base := some .rbp, disp := 48}, 4⟩ := by
  rw [show (((x86Image win).drop 402).take (width 402)) = [0x48,0x8d,0x75,0x30] by cases win <;> decide +kernel]
  rfl

theorem dec406 (win : Bool) : decode (((x86Image win).drop 406).take (width 406)) =
    some ⟨.call (.rel (-651)), 5⟩ := by
  rw [show (((x86Image win).drop 406).take (width 406)) = [0xe8,0x75,0xfd,0xff,0xff] by cases win <;> decide +kernel]
  rfl

theorem dec411 (win : Bool) : decode (((x86Image win).drop 411).take (width 411)) =
    some ⟨.bin .add .q (.reg .rsp) (.imm 344), 7⟩ := by
  rw [show (((x86Image win).drop 411).take (width 411)) = [0x48,0x81,0xc4,0x58,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec418 (win : Bool) : decode (((x86Image win).drop 418).take (width 418)) =
    some ⟨.pop .q (.reg .r15), 2⟩ := by
  rw [show (((x86Image win).drop 418).take (width 418)) = [0x41,0x5f] by cases win <;> decide +kernel]
  rfl

theorem dec420 (win : Bool) : decode (((x86Image win).drop 420).take (width 420)) =
    some ⟨.pop .q (.reg .r14), 2⟩ := by
  rw [show (((x86Image win).drop 420).take (width 420)) = [0x41,0x5e] by cases win <;> decide +kernel]
  rfl

theorem dec422 (win : Bool) : decode (((x86Image win).drop 422).take (width 422)) =
    some ⟨.pop .q (.reg .r13), 2⟩ := by
  rw [show (((x86Image win).drop 422).take (width 422)) = [0x41,0x5d] by cases win <;> decide +kernel]
  rfl

theorem dec424 (win : Bool) : decode (((x86Image win).drop 424).take (width 424)) =
    some ⟨.pop .q (.reg .r12), 2⟩ := by
  rw [show (((x86Image win).drop 424).take (width 424)) = [0x41,0x5c] by cases win <;> decide +kernel]
  rfl

theorem dec426 (win : Bool) : decode (((x86Image win).drop 426).take (width 426)) =
    some ⟨.pop .q (.reg .rbp), 1⟩ := by
  rw [show (((x86Image win).drop 426).take (width 426)) = [0x5d] by cases win <;> decide +kernel]
  rfl

theorem dec427 (win : Bool) : decode (((x86Image win).drop 427).take (width 427)) =
    some ⟨.pop .q (.reg .rbx), 1⟩ := by
  rw [show (((x86Image win).drop 427).take (width 427)) = [0x5b] by cases win <;> decide +kernel]
  rfl

theorem dec428 (win : Bool) : decode (((x86Image win).drop 428).take (width 428)) =
    some ⟨.ret, 1⟩ := by
  rw [show (((x86Image win).drop 428).take (width 428)) = [0xc3] by cases win <;> decide +kernel]
  rfl

end Quic.InitialDerive.X86_64
