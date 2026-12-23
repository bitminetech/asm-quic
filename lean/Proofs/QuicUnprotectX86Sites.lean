import Expected.QuicUnprotectX86Program

namespace Quic.Unprotect.X86_64
open X86 Quic.Unprotect.Registered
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
    some ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩ := by
  rw [show (((x86Image win).drop 10).take (width 10)) = [0x48,0x83,0xec,0x38] by cases win <;> decide +kernel]
  rfl

theorem dec14 (win : Bool) : decode (((x86Image win).drop 14).take (width 14)) =
    some ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ := by
  rw [show (((x86Image win).drop 14).take (width 14)) = [0x48,0x89,0xfb] by cases win <;> decide +kernel]
  rfl

theorem dec17 (win : Bool) : decode (((x86Image win).drop 17).take (width 17)) =
    some ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ := by
  rw [show (((x86Image win).drop 17).take (width 17)) = [0x48,0x89,0xf5] by cases win <;> decide +kernel]
  rfl

theorem dec20 (win : Bool) : decode (((x86Image win).drop 20).take (width 20)) =
    some ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩ := by
  rw [show (((x86Image win).drop 20).take (width 20)) = [0x49,0x89,0xd4] by cases win <;> decide +kernel]
  rfl

theorem dec23 (win : Bool) : decode (((x86Image win).drop 23).take (width 23)) =
    some ⟨.mov .q (.reg .r13) (.reg .rcx), 3⟩ := by
  rw [show (((x86Image win).drop 23).take (width 23)) = [0x49,0x89,0xcd] by cases win <;> decide +kernel]
  rfl

theorem dec26 (win : Bool) : decode (((x86Image win).drop 26).take (width 26)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .r8), 5⟩ := by
  rw [show (((x86Image win).drop 26).take (width 26)) = [0x4c,0x89,0x44,0x24,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec31 (win : Bool) : decode (((x86Image win).drop 31).take (width 31)) =
    some ⟨.mov .d (.reg .rax) (.imm 3), 5⟩ := by
  rw [show (((x86Image win).drop 31).take (width 31)) = [0xb8,0x03,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec36 (win : Bool) : decode (((x86Image win).drop 36).take (width 36)) =
    some ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩ := by
  rw [show (((x86Image win).drop 36).take (width 36)) = [0x4c,0x89,0xe9] by cases win <;> decide +kernel]
  rfl

theorem dec39 (win : Bool) : decode (((x86Image win).drop 39).take (width 39)) =
    some ⟨.bin .sub .q (.reg .rcx) (.imm 20), 4⟩ := by
  rw [show (((x86Image win).drop 39).take (width 39)) = [0x48,0x83,0xe9,0x14] by cases win <;> decide +kernel]
  rfl

theorem dec43 (win : Bool) : decode (((x86Image win).drop 43).take (width 43)) =
    some ⟨.jcc .b 234, 6⟩ := by
  rw [show (((x86Image win).drop 43).take (width 43)) = [0x0f,0x82,0xea,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec49 (win : Bool) : decode (((x86Image win).drop 49).take (width 49)) =
    some ⟨.bin .cmp .q (.reg .r12) (.reg .rcx), 3⟩ := by
  rw [show (((x86Image win).drop 49).take (width 49)) = [0x49,0x39,0xcc] by cases win <;> decide +kernel]
  rfl

theorem dec52 (win : Bool) : decode (((x86Image win).drop 52).take (width 52)) =
    some ⟨.jcc .a 225, 6⟩ := by
  rw [show (((x86Image win).drop 52).take (width 52)) = [0x0f,0x87,0xe1,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec58 (win : Bool) : decode (((x86Image win).drop 58).take (width 58)) =
    some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}), 5⟩ := by
  rw [show (((x86Image win).drop 58).take (width 58)) = [0x48,0x8b,0x4c,0x24,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec63 (win : Bool) : decode (((x86Image win).drop 63).take (width 63)) =
    some ⟨.lea .q .rdi {base := some .rcx, disp := 3368}, 7⟩ := by
  rw [show (((x86Image win).drop 63).take (width 63)) = [0x48,0x8d,0xb9,0x28,0x0d,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec70 (win : Bool) : decode (((x86Image win).drop 70).take (width 70)) =
    some ⟨.lea .q .rsi {base := some .rbp, index := some .r12, disp := 4}, 5⟩ := by
  rw [show (((x86Image win).drop 70).take (width 70)) = [0x4a,0x8d,0x74,0x25,0x04] by cases win <;> decide +kernel]
  rfl

theorem dec75 (win : Bool) : decode (((x86Image win).drop 75).take (width 75)) =
    some ⟨.mov .d (.reg .rdx) (.imm 16), 5⟩ := by
  rw [show (((x86Image win).drop 75).take (width 75)) = [0xba,0x10,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec80 (win : Bool) : decode (((x86Image win).drop 80).take (width 80)) =
    some ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ := by
  rw [show (((x86Image win).drop 80).take (width 80)) = [0x48,0x89,0xf9] by cases win <;> decide +kernel]
  rfl

theorem dec83 (win : Bool) : decode (((x86Image win).drop 83).take (width 83)) =
    some ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ := by
  rw [show (((x86Image win).drop 83).take (width 83)) = [0x48,0x09,0xf1] by cases win <;> decide +kernel]
  rfl

theorem dec86 (win : Bool) : decode (((x86Image win).drop 86).take (width 86)) =
    some ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ := by
  rw [show (((x86Image win).drop 86).take (width 86)) = [0xf6,0xc1,0x07] by cases win <;> decide +kernel]
  rfl

theorem dec89 (win : Bool) : decode (((x86Image win).drop 89).take (width 89)) =
    some ⟨.jcc .ne 36, 2⟩ := by
  rw [show (((x86Image win).drop 89).take (width 89)) = [0x75,0x24] by cases win <;> decide +kernel]
  rfl

theorem dec91 (win : Bool) : decode (((x86Image win).drop 91).take (width 91)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdx), 5⟩ := by
  rw [show (((x86Image win).drop 91).take (width 91)) = [0x48,0x89,0x54,0x24,0x20] by cases win <;> decide +kernel]
  rfl

theorem dec96 (win : Bool) : decode (((x86Image win).drop 96).take (width 96)) =
    some ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ := by
  rw [show (((x86Image win).drop 96).take (width 96)) = [0x48,0x8d,0x0c,0x17] by cases win <;> decide +kernel]
  rfl

theorem dec100 (win : Bool) : decode (((x86Image win).drop 100).take (width 100)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rcx), 5⟩ := by
  rw [show (((x86Image win).drop 100).take (width 100)) = [0x48,0x89,0x4c,0x24,0x28] by cases win <;> decide +kernel]
  rfl

theorem dec105 (win : Bool) : decode (((x86Image win).drop 105).take (width 105)) =
    some ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ := by
  rw [show (((x86Image win).drop 105).take (width 105)) = [0x48,0x8d,0x54,0x24,0x20] by cases win <;> decide +kernel]
  rfl

theorem dec110 (win : Bool) : decode (((x86Image win).drop 110).take (width 110)) =
    some ⟨.call (.rel (-4659)), 5⟩ := by
  rw [show (((x86Image win).drop 110).take (width 110)) = [0xe8,0xcd,0xed,0xff,0xff] by cases win <;> decide +kernel]
  rfl

theorem dec115 (win : Bool) : decode (((x86Image win).drop 115).take (width 115)) =
    some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 5⟩ := by
  rw [show (((x86Image win).drop 115).take (width 115)) = [0x48,0x8b,0x54,0x24,0x20] by cases win <;> decide +kernel]
  rfl

theorem dec120 (win : Bool) : decode (((x86Image win).drop 120).take (width 120)) =
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ := by
  rw [show (((x86Image win).drop 120).take (width 120)) = [0x48,0x8b,0x44,0x24,0x28] by cases win <;> decide +kernel]
  rfl

theorem dec125 (win : Bool) : decode (((x86Image win).drop 125).take (width 125)) =
    some ⟨.jmp (.rel 8), 2⟩ := by
  rw [show (((x86Image win).drop 125).take (width 125)) = [0xeb,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec127 (win : Bool) : decode (((x86Image win).drop 127).take (width 127)) =
    some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ := by
  rw [show (((x86Image win).drop 127).take (width 127)) = [0x48,0x89,0xd1] by cases win <;> decide +kernel]
  rfl

theorem dec130 (win : Bool) : decode (((x86Image win).drop 130).take (width 130)) =
    some ⟨.repstrop .rep .movs .b, 2⟩ := by
  rw [show (((x86Image win).drop 130).take (width 130)) = [0xf3,0xa4] by cases win <;> decide +kernel]
  rfl

theorem dec132 (win : Bool) : decode (((x86Image win).drop 132).take (width 132)) =
    some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ := by
  rw [show (((x86Image win).drop 132).take (width 132)) = [0x48,0x89,0xf8] by cases win <;> decide +kernel]
  rfl

theorem dec135 (win : Bool) : decode (((x86Image win).drop 135).take (width 135)) =
    some ⟨.lea .q .rdi {base := some .rbx, disp := 32}, 4⟩ := by
  rw [show (((x86Image win).drop 135).take (width 135)) = [0x48,0x8d,0x7b,0x20] by cases win <;> decide +kernel]
  rfl

theorem dec139 (win : Bool) : decode (((x86Image win).drop 139).take (width 139)) =
    some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}), 5⟩ := by
  rw [show (((x86Image win).drop 139).take (width 139)) = [0x48,0x8b,0x4c,0x24,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec144 (win : Bool) : decode (((x86Image win).drop 144).take (width 144)) =
    some ⟨.lea .q .rsi {base := some .rcx, disp := 3368}, 7⟩ := by
  rw [show (((x86Image win).drop 144).take (width 144)) = [0x48,0x8d,0xb1,0x28,0x0d,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec151 (win : Bool) : decode (((x86Image win).drop 151).take (width 151)) =
    some ⟨.lea .q .rdx {base := some .rcx, disp := 3384}, 7⟩ := by
  rw [show (((x86Image win).drop 151).take (width 151)) = [0x48,0x8d,0x91,0x38,0x0d,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec158 (win : Bool) : decode (((x86Image win).drop 158).take (width 158)) =
    some ⟨.call (.rel (-1219)), 5⟩ := by
  rw [show (((x86Image win).drop 158).take (width 158)) = [0xe8,0x3d,0xfb,0xff,0xff] by cases win <;> decide +kernel]
  rfl

theorem dec163 (win : Bool) : decode (((x86Image win).drop 163).take (width 163)) =
    some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ := by
  rw [show (((x86Image win).drop 163).take (width 163)) = [0x48,0x85,0xc0] by cases win <;> decide +kernel]
  rfl

theorem dec166 (win : Bool) : decode (((x86Image win).drop 166).take (width 166)) =
    some ⟨.jcc .ne 115, 2⟩ := by
  rw [show (((x86Image win).drop 166).take (width 166)) = [0x75,0x73] by cases win <;> decide +kernel]
  rfl

theorem dec168 (win : Bool) : decode (((x86Image win).drop 168).take (width 168)) =
    some ⟨.movx .zero .d .b .rax (.mem {base := some .rbp}), 4⟩ := by
  rw [show (((x86Image win).drop 168).take (width 168)) = [0x0f,0xb6,0x45,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec172 (win : Bool) : decode (((x86Image win).drop 172).take (width 172)) =
    some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}), 5⟩ := by
  rw [show (((x86Image win).drop 172).take (width 172)) = [0x48,0x8b,0x4c,0x24,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec177 (win : Bool) : decode (((x86Image win).drop 177).take (width 177)) =
    some ⟨.bin .xor .b (.reg .rax) (.mem {base := some .rcx, disp := 3384}), 6⟩ := by
  rw [show (((x86Image win).drop 177).take (width 177)) = [0x32,0x81,0x38,0x0d,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec183 (win : Bool) : decode (((x86Image win).drop 183).take (width 183)) =
    some ⟨.bin .and .d (.reg .rax) (.imm 3), 3⟩ := by
  rw [show (((x86Image win).drop 183).take (width 183)) = [0x83,0xe0,0x03] by cases win <;> decide +kernel]
  rfl

theorem dec186 (win : Bool) : decode (((x86Image win).drop 186).take (width 186)) =
    some ⟨.un .inc .d (.reg .rax), 2⟩ := by
  rw [show (((x86Image win).drop 186).take (width 186)) = [0xff,0xc0] by cases win <;> decide +kernel]
  rfl

theorem dec188 (win : Bool) : decode (((x86Image win).drop 188).take (width 188)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩ := by
  rw [show (((x86Image win).drop 188).take (width 188)) = [0x48,0x89,0x44,0x24,0x18] by cases win <;> decide +kernel]
  rfl

theorem dec193 (win : Bool) : decode (((x86Image win).drop 193).take (width 193)) =
    some ⟨.mov .q (.reg .r11) (.mem {base := some .rsp, disp := 8}), 5⟩ := by
  rw [show (((x86Image win).drop 193).take (width 193)) = [0x4c,0x8b,0x5c,0x24,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec198 (win : Bool) : decode (((x86Image win).drop 198).take (width 198)) =
    some ⟨.lea .q .rdi {base := some .r11, disp := 3368}, 7⟩ := by
  rw [show (((x86Image win).drop 198).take (width 198)) = [0x49,0x8d,0xbb,0x28,0x0d,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec205 (win : Bool) : decode (((x86Image win).drop 205).take (width 205)) =
    some ⟨.lea .q .rsi {base := some .rdi, disp := 8}, 4⟩ := by
  rw [show (((x86Image win).drop 205).take (width 205)) = [0x48,0x8d,0x77,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec209 (win : Bool) : decode (((x86Image win).drop 209).take (width 209)) =
    some ⟨.lea .q .rdx {base := some .r11, disp := 3384}, 7⟩ := by
  rw [show (((x86Image win).drop 209).take (width 209)) = [0x49,0x8d,0x93,0x38,0x0d,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec216 (win : Bool) : decode (((x86Image win).drop 216).take (width 216)) =
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩ := by
  rw [show (((x86Image win).drop 216).take (width 216)) = [0x48,0x8b,0x44,0x24,0x18] by cases win <;> decide +kernel]
  rfl

theorem dec221 (win : Bool) : decode (((x86Image win).drop 221).take (width 221)) =
    some ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩ := by
  rw [show (((x86Image win).drop 221).take (width 221)) = [0x48,0x89,0x06] by cases win <;> decide +kernel]
  rfl

theorem dec224 (win : Bool) : decode (((x86Image win).drop 224).take (width 224)) =
    some ⟨.movx .zero .d .b .rax (.mem {base := some .rbp}), 4⟩ := by
  rw [show (((x86Image win).drop 224).take (width 224)) = [0x0f,0xb6,0x45,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec228 (win : Bool) : decode (((x86Image win).drop 228).take (width 228)) =
    some ⟨.mov .q (.mem {base := some .rdi}) (.reg .rax), 3⟩ := by
  rw [show (((x86Image win).drop 228).take (width 228)) = [0x48,0x89,0x07] by cases win <;> decide +kernel]
  rfl

theorem dec231 (win : Bool) : decode (((x86Image win).drop 231).take (width 231)) =
    some ⟨.mov .q (.reg .r10) (.reg .r12), 3⟩ := by
  rw [show (((x86Image win).drop 231).take (width 231)) = [0x4d,0x89,0xe2] by cases win <;> decide +kernel]
  rfl

theorem dec234 (win : Bool) : decode (((x86Image win).drop 234).take (width 234)) =
    some ⟨.mov .d (.reg .rax) (.mem {base := some .rbp, index := some .r10}), 5⟩ := by
  rw [show (((x86Image win).drop 234).take (width 234)) = [0x42,0x8b,0x44,0x15,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec239 (win : Bool) : decode (((x86Image win).drop 239).take (width 239)) =
    some ⟨.mov .d (.mem {base := some .rdi, disp := 1}) (.reg .rax), 3⟩ := by
  rw [show (((x86Image win).drop 239).take (width 239)) = [0x89,0x47,0x01] by cases win <;> decide +kernel]
  rfl

theorem dec242 (win : Bool) : decode (((x86Image win).drop 242).take (width 242)) =
    some ⟨.call (.rel (-951)), 5⟩ := by
  rw [show (((x86Image win).drop 242).take (width 242)) = [0xe8,0x49,0xfc,0xff,0xff] by cases win <;> decide +kernel]
  rfl

theorem dec247 (win : Bool) : decode (((x86Image win).drop 247).take (width 247)) =
    some ⟨.mov .q (.reg .r11) (.mem {base := some .rsp, disp := 8}), 5⟩ := by
  rw [show (((x86Image win).drop 247).take (width 247)) = [0x4c,0x8b,0x5c,0x24,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec252 (win : Bool) : decode (((x86Image win).drop 252).take (width 252)) =
    some ⟨.mov .q (.reg .r10) (.reg .r12), 3⟩ := by
  rw [show (((x86Image win).drop 252).take (width 252)) = [0x4d,0x89,0xe2] by cases win <;> decide +kernel]
  rfl

theorem dec255 (win : Bool) : decode (((x86Image win).drop 255).take (width 255)) =
    some ⟨.mov .d (.reg .rax) (.mem {base := some .r11, disp := 3369}), 7⟩ := by
  rw [show (((x86Image win).drop 255).take (width 255)) = [0x41,0x8b,0x83,0x29,0x0d,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec262 (win : Bool) : decode (((x86Image win).drop 262).take (width 262)) =
    some ⟨.mov .d (.mem {base := some .rbp, index := some .r10}) (.reg .rax), 5⟩ := by
  rw [show (((x86Image win).drop 262).take (width 262)) = [0x42,0x89,0x44,0x15,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec267 (win : Bool) : decode (((x86Image win).drop 267).take (width 267)) =
    some ⟨.movx .zero .d .b .rax (.mem {base := some .r11, disp := 3368}), 8⟩ := by
  rw [show (((x86Image win).drop 267).take (width 267)) = [0x41,0x0f,0xb6,0x83,0x28,0x0d,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec275 (win : Bool) : decode (((x86Image win).drop 275).take (width 275)) =
    some ⟨.mov .b (.mem {base := some .rbp}) (.reg .rax), 3⟩ := by
  rw [show (((x86Image win).drop 275).take (width 275)) = [0x88,0x45,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec278 (win : Bool) : decode (((x86Image win).drop 278).take (width 278)) =
    some ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ := by
  rw [show (((x86Image win).drop 278).take (width 278)) = [0xb8,0x00,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec283 (win : Bool) : decode (((x86Image win).drop 283).take (width 283)) =
    some ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩ := by
  rw [show (((x86Image win).drop 283).take (width 283)) = [0x48,0x83,0xc4,0x38] by cases win <;> decide +kernel]
  rfl

theorem dec287 (win : Bool) : decode (((x86Image win).drop 287).take (width 287)) =
    some ⟨.pop .q (.reg .r15), 2⟩ := by
  rw [show (((x86Image win).drop 287).take (width 287)) = [0x41,0x5f] by cases win <;> decide +kernel]
  rfl

theorem dec289 (win : Bool) : decode (((x86Image win).drop 289).take (width 289)) =
    some ⟨.pop .q (.reg .r14), 2⟩ := by
  rw [show (((x86Image win).drop 289).take (width 289)) = [0x41,0x5e] by cases win <;> decide +kernel]
  rfl

theorem dec291 (win : Bool) : decode (((x86Image win).drop 291).take (width 291)) =
    some ⟨.pop .q (.reg .r13), 2⟩ := by
  rw [show (((x86Image win).drop 291).take (width 291)) = [0x41,0x5d] by cases win <;> decide +kernel]
  rfl

theorem dec293 (win : Bool) : decode (((x86Image win).drop 293).take (width 293)) =
    some ⟨.pop .q (.reg .r12), 2⟩ := by
  rw [show (((x86Image win).drop 293).take (width 293)) = [0x41,0x5c] by cases win <;> decide +kernel]
  rfl

theorem dec295 (win : Bool) : decode (((x86Image win).drop 295).take (width 295)) =
    some ⟨.pop .q (.reg .rbp), 1⟩ := by
  rw [show (((x86Image win).drop 295).take (width 295)) = [0x5d] by cases win <;> decide +kernel]
  rfl

theorem dec296 (win : Bool) : decode (((x86Image win).drop 296).take (width 296)) =
    some ⟨.pop .q (.reg .rbx), 1⟩ := by
  rw [show (((x86Image win).drop 296).take (width 296)) = [0x5b] by cases win <;> decide +kernel]
  rfl

theorem dec297 (win : Bool) : decode (((x86Image win).drop 297).take (width 297)) =
    some ⟨.ret, 1⟩ := by
  rw [show (((x86Image win).drop 297).take (width 297)) = [0xc3] by cases win <;> decide +kernel]
  rfl

end Quic.Unprotect.X86_64
