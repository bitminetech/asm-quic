import Expected.QuicHkdfExtractX86Program

namespace Quic.HkdfExtract.X86_64
open X86 Quic.HkdfExtract.Registered
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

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
    some ⟨.bin .sub .q (.reg .rsp) (.imm 328), 7⟩ := by
  rw [show (((x86Image win).drop 10).take (width 10)) = [0x48,0x81,0xec,0x48,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec17 (win : Bool) : decode (((x86Image win).drop 17).take (width 17)) =
    some ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ := by
  rw [show (((x86Image win).drop 17).take (width 17)) = [0x48,0x89,0xfb] by cases win <;> decide +kernel]
  rfl

theorem dec20 (win : Bool) : decode (((x86Image win).drop 20).take (width 20)) =
    some ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ := by
  rw [show (((x86Image win).drop 20).take (width 20)) = [0x48,0x89,0xf5] by cases win <;> decide +kernel]
  rfl

theorem dec23 (win : Bool) : decode (((x86Image win).drop 23).take (width 23)) =
    some ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩ := by
  rw [show (((x86Image win).drop 23).take (width 23)) = [0x49,0x89,0xd4] by cases win <;> decide +kernel]
  rfl

theorem dec26 (win : Bool) : decode (((x86Image win).drop 26).take (width 26)) =
    some ⟨.mov .d (.reg .rax) (.imm 32), 5⟩ := by
  rw [show (((x86Image win).drop 26).take (width 26)) = [0xb8,0x20,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec31 (win : Bool) : decode (((x86Image win).drop 31).take (width 31)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax), 5⟩ := by
  rw [show (((x86Image win).drop 31).take (width 31)) = [0x48,0x89,0x44,0x24,0x30] by cases win <;> decide +kernel]
  rfl

theorem dec36 (win : Bool) : decode (((x86Image win).drop 36).take (width 36)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 56), 9⟩ := by
  rw [show (((x86Image win).drop 36).take (width 36)) = [0x48,0xc7,0x44,0x24,0x20,0x38,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec45 (win : Bool) : decode (((x86Image win).drop 45).take (width 45)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 24), 9⟩ := by
  rw [show (((x86Image win).drop 45).take (width 45)) = [0x48,0xc7,0x44,0x24,0x28,0x18,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec54 (win : Bool) : decode (((x86Image win).drop 54).take (width 54)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .rax), 5⟩ := by
  rw [show (((x86Image win).drop 54).take (width 54)) = [0x48,0x89,0x44,0x24,0x68] by cases win <;> decide +kernel]
  rfl

theorem dec59 (win : Bool) : decode (((x86Image win).drop 59).take (width 59)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.imm 56), 9⟩ := by
  rw [show (((x86Image win).drop 59).take (width 59)) = [0x48,0xc7,0x44,0x24,0x58,0x38,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec68 (win : Bool) : decode (((x86Image win).drop 68).take (width 68)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.imm 24), 9⟩ := by
  rw [show (((x86Image win).drop 68).take (width 68)) = [0x48,0xc7,0x44,0x24,0x60,0x18,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec77 (win : Bool) : decode (((x86Image win).drop 77).take (width 77)) =
    some ⟨.lea .q .rdi {base := some .rsp, disp := 56}, 5⟩ := by
  rw [show (((x86Image win).drop 77).take (width 77)) = [0x48,0x8d,0x7c,0x24,0x38] by cases win <;> decide +kernel]
  rfl

theorem dec82 (win : Bool) : decode (((x86Image win).drop 82).take (width 82)) =
    some ⟨.mov .d (.reg .rsi) (.imm 32), 5⟩ := by
  rw [show (((x86Image win).drop 82).take (width 82)) = [0xbe,0x20,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec87 (win : Bool) : decode (((x86Image win).drop 87).take (width 87)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 304}) (.reg .rsi), 8⟩ := by
  rw [show (((x86Image win).drop 87).take (width 87)) = [0x48,0x89,0xb4,0x24,0x30,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec95 (win : Bool) : decode (((x86Image win).drop 95).take (width 95)) =
    some ⟨.lea .q .rsi {base := some .rsp, disp := 304}, 8⟩ := by
  rw [show (((x86Image win).drop 95).take (width 95)) = [0x48,0x8d,0xb4,0x24,0x30,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec103 (win : Bool) : decode (((x86Image win).drop 103).take (width 103)) =
    some ⟨.call (.rel (-19772)), 5⟩ := by
  rw [show (((x86Image win).drop 103).take (width 103)) = [0xe8,0xc4,0xb2,0xff,0xff] by cases win <;> decide +kernel]
  rfl

theorem dec108 (win : Bool) : decode (((x86Image win).drop 108).take (width 108)) =
    some ⟨.lea .q .rdi {base := some .rsp, disp := 112}, 5⟩ := by
  rw [show (((x86Image win).drop 108).take (width 108)) = [0x48,0x8d,0x7c,0x24,0x70] by cases win <;> decide +kernel]
  rfl

theorem dec113 (win : Bool) : decode (((x86Image win).drop 113).take (width 113)) =
    some ⟨.mov .d (.reg .rsi) (.imm 32), 5⟩ := by
  rw [show (((x86Image win).drop 113).take (width 113)) = [0xbe,0x20,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec118 (win : Bool) : decode (((x86Image win).drop 118).take (width 118)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 304}) (.reg .rsi), 8⟩ := by
  rw [show (((x86Image win).drop 118).take (width 118)) = [0x48,0x89,0xb4,0x24,0x30,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec126 (win : Bool) : decode (((x86Image win).drop 126).take (width 126)) =
    some ⟨.lea .q .rsi {base := some .rsp, disp := 304}, 8⟩ := by
  rw [show (((x86Image win).drop 126).take (width 126)) = [0x48,0x8d,0xb4,0x24,0x30,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec134 (win : Bool) : decode (((x86Image win).drop 134).take (width 134)) =
    some ⟨.call (.rel (-19803)), 5⟩ := by
  rw [show (((x86Image win).drop 134).take (width 134)) = [0xe8,0xa5,0xb2,0xff,0xff] by cases win <;> decide +kernel]
  rfl

theorem dec139 (win : Bool) : decode (((x86Image win).drop 139).take (width 139)) =
    some ⟨.bin .test .q (.reg .rbx) (.reg .rbx), 3⟩ := by
  rw [show (((x86Image win).drop 139).take (width 139)) = [0x48,0x85,0xdb] by cases win <;> decide +kernel]
  rfl

theorem dec142 (win : Bool) : decode (((x86Image win).drop 142).take (width 142)) =
    some ⟨.jcc .e 83, 2⟩ := by
  rw [show (((x86Image win).drop 142).take (width 142)) = [0x74,0x53] by cases win <;> decide +kernel]
  rfl

theorem dec144 (win : Bool) : decode (((x86Image win).drop 144).take (width 144)) =
    some ⟨.lea .q .rdi {base := some .rsp, disp := 56}, 5⟩ := by
  rw [show (((x86Image win).drop 144).take (width 144)) = [0x48,0x8d,0x7c,0x24,0x38] by cases win <;> decide +kernel]
  rfl

theorem dec149 (win : Bool) : decode (((x86Image win).drop 149).take (width 149)) =
    some ⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩ := by
  rw [show (((x86Image win).drop 149).take (width 149)) = [0x48,0x89,0xde] by cases win <;> decide +kernel]
  rfl

theorem dec152 (win : Bool) : decode (((x86Image win).drop 152).take (width 152)) =
    some ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩ := by
  rw [show (((x86Image win).drop 152).take (width 152)) = [0xba,0x20,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec157 (win : Bool) : decode (((x86Image win).drop 157).take (width 157)) =
    some ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ := by
  rw [show (((x86Image win).drop 157).take (width 157)) = [0x48,0x89,0xf9] by cases win <;> decide +kernel]
  rfl

theorem dec160 (win : Bool) : decode (((x86Image win).drop 160).take (width 160)) =
    some ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ := by
  rw [show (((x86Image win).drop 160).take (width 160)) = [0x48,0x09,0xf1] by cases win <;> decide +kernel]
  rfl

theorem dec163 (win : Bool) : decode (((x86Image win).drop 163).take (width 163)) =
    some ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ := by
  rw [show (((x86Image win).drop 163).take (width 163)) = [0xf6,0xc1,0x07] by cases win <;> decide +kernel]
  rfl

theorem dec166 (win : Bool) : decode (((x86Image win).drop 166).take (width 166)) =
    some ⟨.jcc .ne 51, 2⟩ := by
  rw [show (((x86Image win).drop 166).take (width 166)) = [0x75,0x33] by cases win <;> decide +kernel]
  rfl

theorem dec168 (win : Bool) : decode (((x86Image win).drop 168).take (width 168)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 304}) (.reg .rdx), 8⟩ := by
  rw [show (((x86Image win).drop 168).take (width 168)) = [0x48,0x89,0x94,0x24,0x30,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec176 (win : Bool) : decode (((x86Image win).drop 176).take (width 176)) =
    some ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ := by
  rw [show (((x86Image win).drop 176).take (width 176)) = [0x48,0x8d,0x0c,0x17] by cases win <;> decide +kernel]
  rfl

theorem dec180 (win : Bool) : decode (((x86Image win).drop 180).take (width 180)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 312}) (.reg .rcx), 8⟩ := by
  rw [show (((x86Image win).drop 180).take (width 180)) = [0x48,0x89,0x8c,0x24,0x38,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec188 (win : Bool) : decode (((x86Image win).drop 188).take (width 188)) =
    some ⟨.lea .q .rdx {base := some .rsp, disp := 304}, 8⟩ := by
  rw [show (((x86Image win).drop 188).take (width 188)) = [0x48,0x8d,0x94,0x24,0x30,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec196 (win : Bool) : decode (((x86Image win).drop 196).take (width 196)) =
    some ⟨.call (.rel (-19881)), 5⟩ := by
  rw [show (((x86Image win).drop 196).take (width 196)) = [0xe8,0x57,0xb2,0xff,0xff] by cases win <;> decide +kernel]
  rfl

theorem dec201 (win : Bool) : decode (((x86Image win).drop 201).take (width 201)) =
    some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 304}), 8⟩ := by
  rw [show (((x86Image win).drop 201).take (width 201)) = [0x48,0x8b,0x94,0x24,0x30,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec209 (win : Bool) : decode (((x86Image win).drop 209).take (width 209)) =
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 312}), 8⟩ := by
  rw [show (((x86Image win).drop 209).take (width 209)) = [0x48,0x8b,0x84,0x24,0x38,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec217 (win : Bool) : decode (((x86Image win).drop 217).take (width 217)) =
    some ⟨.jmp (.rel 8), 2⟩ := by
  rw [show (((x86Image win).drop 217).take (width 217)) = [0xeb,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec219 (win : Bool) : decode (((x86Image win).drop 219).take (width 219)) =
    some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ := by
  rw [show (((x86Image win).drop 219).take (width 219)) = [0x48,0x89,0xd1] by cases win <;> decide +kernel]
  rfl

theorem dec222 (win : Bool) : decode (((x86Image win).drop 222).take (width 222)) =
    some ⟨.repstrop .rep .movs .b, 2⟩ := by
  rw [show (((x86Image win).drop 222).take (width 222)) = [0xf3,0xa4] by cases win <;> decide +kernel]
  rfl

theorem dec224 (win : Bool) : decode (((x86Image win).drop 224).take (width 224)) =
    some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ := by
  rw [show (((x86Image win).drop 224).take (width 224)) = [0x48,0x89,0xf8] by cases win <;> decide +kernel]
  rfl

theorem dec227 (win : Bool) : decode (((x86Image win).drop 227).take (width 227)) =
    some ⟨.bin .test .q (.reg .rbp) (.reg .rbp), 3⟩ := by
  rw [show (((x86Image win).drop 227).take (width 227)) = [0x48,0x85,0xed] by cases win <;> decide +kernel]
  rfl

theorem dec230 (win : Bool) : decode (((x86Image win).drop 230).take (width 230)) =
    some ⟨.jcc .e 83, 2⟩ := by
  rw [show (((x86Image win).drop 230).take (width 230)) = [0x74,0x53] by cases win <;> decide +kernel]
  rfl

theorem dec232 (win : Bool) : decode (((x86Image win).drop 232).take (width 232)) =
    some ⟨.lea .q .rdi {base := some .rsp, disp := 112}, 5⟩ := by
  rw [show (((x86Image win).drop 232).take (width 232)) = [0x48,0x8d,0x7c,0x24,0x70] by cases win <;> decide +kernel]
  rfl

theorem dec237 (win : Bool) : decode (((x86Image win).drop 237).take (width 237)) =
    some ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩ := by
  rw [show (((x86Image win).drop 237).take (width 237)) = [0x48,0x89,0xee] by cases win <;> decide +kernel]
  rfl

theorem dec240 (win : Bool) : decode (((x86Image win).drop 240).take (width 240)) =
    some ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩ := by
  rw [show (((x86Image win).drop 240).take (width 240)) = [0xba,0x20,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec245 (win : Bool) : decode (((x86Image win).drop 245).take (width 245)) =
    some ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ := by
  rw [show (((x86Image win).drop 245).take (width 245)) = [0x48,0x89,0xf9] by cases win <;> decide +kernel]
  rfl

theorem dec248 (win : Bool) : decode (((x86Image win).drop 248).take (width 248)) =
    some ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ := by
  rw [show (((x86Image win).drop 248).take (width 248)) = [0x48,0x09,0xf1] by cases win <;> decide +kernel]
  rfl

theorem dec251 (win : Bool) : decode (((x86Image win).drop 251).take (width 251)) =
    some ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ := by
  rw [show (((x86Image win).drop 251).take (width 251)) = [0xf6,0xc1,0x07] by cases win <;> decide +kernel]
  rfl

theorem dec254 (win : Bool) : decode (((x86Image win).drop 254).take (width 254)) =
    some ⟨.jcc .ne 51, 2⟩ := by
  rw [show (((x86Image win).drop 254).take (width 254)) = [0x75,0x33] by cases win <;> decide +kernel]
  rfl

theorem dec256 (win : Bool) : decode (((x86Image win).drop 256).take (width 256)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 304}) (.reg .rdx), 8⟩ := by
  rw [show (((x86Image win).drop 256).take (width 256)) = [0x48,0x89,0x94,0x24,0x30,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec264 (win : Bool) : decode (((x86Image win).drop 264).take (width 264)) =
    some ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ := by
  rw [show (((x86Image win).drop 264).take (width 264)) = [0x48,0x8d,0x0c,0x17] by cases win <;> decide +kernel]
  rfl

theorem dec268 (win : Bool) : decode (((x86Image win).drop 268).take (width 268)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 312}) (.reg .rcx), 8⟩ := by
  rw [show (((x86Image win).drop 268).take (width 268)) = [0x48,0x89,0x8c,0x24,0x38,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec276 (win : Bool) : decode (((x86Image win).drop 276).take (width 276)) =
    some ⟨.lea .q .rdx {base := some .rsp, disp := 304}, 8⟩ := by
  rw [show (((x86Image win).drop 276).take (width 276)) = [0x48,0x8d,0x94,0x24,0x30,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec284 (win : Bool) : decode (((x86Image win).drop 284).take (width 284)) =
    some ⟨.call (.rel (-19969)), 5⟩ := by
  rw [show (((x86Image win).drop 284).take (width 284)) = [0xe8,0xff,0xb1,0xff,0xff] by cases win <;> decide +kernel]
  rfl

theorem dec289 (win : Bool) : decode (((x86Image win).drop 289).take (width 289)) =
    some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 304}), 8⟩ := by
  rw [show (((x86Image win).drop 289).take (width 289)) = [0x48,0x8b,0x94,0x24,0x30,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec297 (win : Bool) : decode (((x86Image win).drop 297).take (width 297)) =
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 312}), 8⟩ := by
  rw [show (((x86Image win).drop 297).take (width 297)) = [0x48,0x8b,0x84,0x24,0x38,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec305 (win : Bool) : decode (((x86Image win).drop 305).take (width 305)) =
    some ⟨.jmp (.rel 8), 2⟩ := by
  rw [show (((x86Image win).drop 305).take (width 305)) = [0xeb,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec307 (win : Bool) : decode (((x86Image win).drop 307).take (width 307)) =
    some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ := by
  rw [show (((x86Image win).drop 307).take (width 307)) = [0x48,0x89,0xd1] by cases win <;> decide +kernel]
  rfl

theorem dec310 (win : Bool) : decode (((x86Image win).drop 310).take (width 310)) =
    some ⟨.repstrop .rep .movs .b, 2⟩ := by
  rw [show (((x86Image win).drop 310).take (width 310)) = [0xf3,0xa4] by cases win <;> decide +kernel]
  rfl

theorem dec312 (win : Bool) : decode (((x86Image win).drop 312).take (width 312)) =
    some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ := by
  rw [show (((x86Image win).drop 312).take (width 312)) = [0x48,0x89,0xf8] by cases win <;> decide +kernel]
  rfl

theorem dec315 (win : Bool) : decode (((x86Image win).drop 315).take (width 315)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 144}) (.imm 160), 12⟩ := by
  rw [show (((x86Image win).drop 315).take (width 315)) = [0x48,0xc7,0x84,0x24,0x90,0x00,0x00,0x00,0xa0,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec327 (win : Bool) : decode (((x86Image win).drop 327).take (width 327)) =
    some ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩ := by
  rw [show (((x86Image win).drop 327).take (width 327)) = [0x48,0x8d,0x7c,0x24,0x20] by cases win <;> decide +kernel]
  rfl

theorem dec332 (win : Bool) : decode (((x86Image win).drop 332).take (width 332)) =
    some ⟨.lea .q .rsi {base := some .rsp, disp := 88}, 5⟩ := by
  rw [show (((x86Image win).drop 332).take (width 332)) = [0x48,0x8d,0x74,0x24,0x58] by cases win <;> decide +kernel]
  rfl

theorem dec337 (win : Bool) : decode (((x86Image win).drop 337).take (width 337)) =
    some ⟨.lea .q .rdx {base := some .rsp, disp := 144}, 8⟩ := by
  rw [show (((x86Image win).drop 337).take (width 337)) = [0x48,0x8d,0x94,0x24,0x90,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec345 (win : Bool) : decode (((x86Image win).drop 345).take (width 345)) =
    some ⟨.mov .q (.reg .rcx) (.reg .r12), 3⟩ := by
  rw [show (((x86Image win).drop 345).take (width 345)) = [0x4c,0x89,0xe1] by cases win <;> decide +kernel]
  rfl

theorem dec348 (win : Bool) : decode (((x86Image win).drop 348).take (width 348)) =
    some ⟨.call (.rel (if win then (-59633) else 58159)), 5⟩ := by
  rw [show (((x86Image win).drop 348).take (width 348)) = (if win then [0xe8,0x0f,0x17,0xff,0xff] else [0xe8,0x2f,0xe3,0x00,0x00]) by cases win <;> decide +kernel]
  cases win <;> rfl

theorem dec353 (win : Bool) : decode (((x86Image win).drop 353).take (width 353)) =
    some ⟨.bin .add .q (.reg .rsp) (.imm 328), 7⟩ := by
  rw [show (((x86Image win).drop 353).take (width 353)) = [0x48,0x81,0xc4,0x48,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec360 (win : Bool) : decode (((x86Image win).drop 360).take (width 360)) =
    some ⟨.pop .q (.reg .r15), 2⟩ := by
  rw [show (((x86Image win).drop 360).take (width 360)) = [0x41,0x5f] by cases win <;> decide +kernel]
  rfl

theorem dec362 (win : Bool) : decode (((x86Image win).drop 362).take (width 362)) =
    some ⟨.pop .q (.reg .r14), 2⟩ := by
  rw [show (((x86Image win).drop 362).take (width 362)) = [0x41,0x5e] by cases win <;> decide +kernel]
  rfl

theorem dec364 (win : Bool) : decode (((x86Image win).drop 364).take (width 364)) =
    some ⟨.pop .q (.reg .r13), 2⟩ := by
  rw [show (((x86Image win).drop 364).take (width 364)) = [0x41,0x5d] by cases win <;> decide +kernel]
  rfl

theorem dec366 (win : Bool) : decode (((x86Image win).drop 366).take (width 366)) =
    some ⟨.pop .q (.reg .r12), 2⟩ := by
  rw [show (((x86Image win).drop 366).take (width 366)) = [0x41,0x5c] by cases win <;> decide +kernel]
  rfl

theorem dec368 (win : Bool) : decode (((x86Image win).drop 368).take (width 368)) =
    some ⟨.pop .q (.reg .rbp), 1⟩ := by
  rw [show (((x86Image win).drop 368).take (width 368)) = [0x5d] by cases win <;> decide +kernel]
  rfl

theorem dec369 (win : Bool) : decode (((x86Image win).drop 369).take (width 369)) =
    some ⟨.pop .q (.reg .rbx), 1⟩ := by
  rw [show (((x86Image win).drop 369).take (width 369)) = [0x5b] by cases win <;> decide +kernel]
  rfl

theorem dec370 (win : Bool) : decode (((x86Image win).drop 370).take (width 370)) =
    some ⟨.ret, 1⟩ := by
  rw [show (((x86Image win).drop 370).take (width 370)) = [0xc3] by cases win <;> decide +kernel]
  rfl

end Quic.HkdfExtract.X86_64
