import Expected.QuicPeerIDOkX86Program

namespace Quic.PeerIDOk.X86_64
open X86
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

theorem dec0 (win : Bool) : decode (((text win).drop 0).take (width 0)) = some ⟨.push .q (.reg .rbx), 1⟩ := by
  rw [show (((text win).drop 0).take (width 0)) = [0x53] by cases win <;> decide +kernel]
  rfl

theorem dec1 (win : Bool) : decode (((text win).drop 1).take (width 1)) = some ⟨.push .q (.reg .rbp), 1⟩ := by
  rw [show (((text win).drop 1).take (width 1)) = [0x55] by cases win <;> decide +kernel]
  rfl

theorem dec2 (win : Bool) : decode (((text win).drop 2).take (width 2)) = some ⟨.push .q (.reg .r12), 2⟩ := by
  rw [show (((text win).drop 2).take (width 2)) = [0x41,0x54] by cases win <;> decide +kernel]
  rfl

theorem dec4 (win : Bool) : decode (((text win).drop 4).take (width 4)) = some ⟨.push .q (.reg .r13), 2⟩ := by
  rw [show (((text win).drop 4).take (width 4)) = [0x41,0x55] by cases win <;> decide +kernel]
  rfl

theorem dec6 (win : Bool) : decode (((text win).drop 6).take (width 6)) = some ⟨.push .q (.reg .r14), 2⟩ := by
  rw [show (((text win).drop 6).take (width 6)) = [0x41,0x56] by cases win <;> decide +kernel]
  rfl

theorem dec8 (win : Bool) : decode (((text win).drop 8).take (width 8)) = some ⟨.push .q (.reg .r15), 2⟩ := by
  rw [show (((text win).drop 8).take (width 8)) = [0x41,0x57] by cases win <;> decide +kernel]
  rfl

theorem dec10 (win : Bool) : decode (((text win).drop 10).take (width 10)) = some ⟨.bin .sub .q (.reg .rsp) (.imm 296), 7⟩ := by
  rw [show (((text win).drop 10).take (width 10)) = [0x48,0x81,0xec,0x28,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec17 (win : Bool) : decode (((text win).drop 17).take (width 17)) = some ⟨.mov .q (.reg .r12) (.mem {base := some .rbp, disp := 312}), 7⟩ := by
  rw [show (((text win).drop 17).take (width 17)) = [0x4c,0x8b,0xa5,0x38,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec24 (win : Bool) : decode (((text win).drop 24).take (width 24)) = some ⟨.bin .cmp .q (.reg .r12) (.imm 42), 4⟩ := by
  rw [show (((text win).drop 24).take (width 24)) = [0x49,0x83,0xfc,0x2a] by cases win <;> decide +kernel]
  rfl

theorem dec28 (win : Bool) : decode (((text win).drop 28).take (width 28)) = some ⟨.jcc .a 114, 2⟩ := by
  rw [show (((text win).drop 28).take (width 28)) = [0x77,0x72] by cases win <;> decide +kernel]
  rfl

theorem dec30 (win : Bool) : decode (((text win).drop 30).take (width 30)) = some ⟨.mov .b (.mem {base := some .rsp, disp := 190}) (.imm 0), 8⟩ := by
  rw [show (((text win).drop 30).take (width 30)) = [0xc6,0x84,0x24,0xbe,0x00,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec38 (win : Bool) : decode (((text win).drop 38).take (width 38)) = some ⟨.mov .b (.mem {base := some .rsp, disp := 191}) (.reg .r12), 8⟩ := by
  rw [show (((text win).drop 38).take (width 38)) = [0x44,0x88,0xa4,0x24,0xbf,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec46 (win : Bool) : decode (((text win).drop 46).take (width 46)) = some ⟨.lea .q .rdi {base := some .rsp, disp := 192}, 8⟩ := by
  rw [show (((text win).drop 46).take (width 46)) = [0x48,0x8d,0xbc,0x24,0xc0,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec54 (win : Bool) : decode (((text win).drop 54).take (width 54)) = some ⟨.lea .q .rsi {base := some .rbp, disp := 320}, 7⟩ := by
  rw [show (((text win).drop 54).take (width 54)) = [0x48,0x8d,0xb5,0x40,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec61 (win : Bool) : decode (((text win).drop 61).take (width 61)) = some ⟨.mov .q (.reg .rdx) (.reg .r12), 3⟩ := by
  rw [show (((text win).drop 61).take (width 61)) = [0x4c,0x89,0xe2] by cases win <;> decide +kernel]
  rfl

theorem dec64 (win : Bool) : decode (((text win).drop 64).take (width 64)) = some ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ := by
  rw [show (((text win).drop 64).take (width 64)) = [0x48,0x89,0xf9] by cases win <;> decide +kernel]
  rfl

theorem dec67 (win : Bool) : decode (((text win).drop 67).take (width 67)) = some ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ := by
  rw [show (((text win).drop 67).take (width 67)) = [0x48,0x09,0xf1] by cases win <;> decide +kernel]
  rfl

theorem dec70 (win : Bool) : decode (((text win).drop 70).take (width 70)) = some ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ := by
  rw [show (((text win).drop 70).take (width 70)) = [0xf6,0xc1,0x07] by cases win <;> decide +kernel]
  rfl

theorem dec73 (win : Bool) : decode (((text win).drop 73).take (width 73)) = some ⟨.jcc .ne 51, 2⟩ := by
  rw [show (((text win).drop 73).take (width 73)) = [0x75,0x33] by cases win <;> decide +kernel]
  rfl

theorem dec75 (win : Bool) : decode (((text win).drop 75).take (width 75)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 240}) (.reg .rdx), 8⟩ := by
  rw [show (((text win).drop 75).take (width 75)) = [0x48,0x89,0x94,0x24,0xf0,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec83 (win : Bool) : decode (((text win).drop 83).take (width 83)) = some ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ := by
  rw [show (((text win).drop 83).take (width 83)) = [0x48,0x8d,0x0c,0x17] by cases win <;> decide +kernel]
  rfl

theorem dec87 (win : Bool) : decode (((text win).drop 87).take (width 87)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 248}) (.reg .rcx), 8⟩ := by
  rw [show (((text win).drop 87).take (width 87)) = [0x48,0x89,0x8c,0x24,0xf8,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec95 (win : Bool) : decode (((text win).drop 95).take (width 95)) = some ⟨.lea .q .rdx {base := some .rsp, disp := 240}, 8⟩ := by
  rw [show (((text win).drop 95).take (width 95)) = [0x48,0x8d,0x94,0x24,0xf0,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec103 (win : Bool) : decode (((text win).drop 103).take (width 103)) = some ⟨.call (.rel (-9404)), 5⟩ := by
  rw [show (((text win).drop 103).take (width 103)) = [0xe8,0x44,0xdb,0xff,0xff] by cases win <;> decide +kernel]
  rfl

theorem dec108 (win : Bool) : decode (((text win).drop 108).take (width 108)) = some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 240}), 8⟩ := by
  rw [show (((text win).drop 108).take (width 108)) = [0x48,0x8b,0x94,0x24,0xf0,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec116 (win : Bool) : decode (((text win).drop 116).take (width 116)) = some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 248}), 8⟩ := by
  rw [show (((text win).drop 116).take (width 116)) = [0x48,0x8b,0x84,0x24,0xf8,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec124 (win : Bool) : decode (((text win).drop 124).take (width 124)) = some ⟨.jmp (.rel 8), 2⟩ := by
  rw [show (((text win).drop 124).take (width 124)) = [0xeb,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec126 (win : Bool) : decode (((text win).drop 126).take (width 126)) = some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ := by
  rw [show (((text win).drop 126).take (width 126)) = [0x48,0x89,0xd1] by cases win <;> decide +kernel]
  rfl

theorem dec129 (win : Bool) : decode (((text win).drop 129).take (width 129)) = some ⟨.repstrop .rep .movs .b, 2⟩ := by
  rw [show (((text win).drop 129).take (width 129)) = [0xf3,0xa4] by cases win <;> decide +kernel]
  rfl

theorem dec131 (win : Bool) : decode (((text win).drop 131).take (width 131)) = some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ := by
  rw [show (((text win).drop 131).take (width 131)) = [0x48,0x89,0xf8] by cases win <;> decide +kernel]
  rfl

theorem dec134 (win : Bool) : decode (((text win).drop 134).take (width 134)) = some ⟨.lea .q .r13 {base := some .r12, disp := 2}, 5⟩ := by
  rw [show (((text win).drop 134).take (width 134)) = [0x4d,0x8d,0x6c,0x24,0x02] by cases win <;> decide +kernel]
  rfl

theorem dec139 (win : Bool) : decode (((text win).drop 139).take (width 139)) = some ⟨.jmp (.rel 148), 5⟩ := by
  rw [show (((text win).drop 139).take (width 139)) = [0xe9,0x94,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec144 (win : Bool) : decode (((text win).drop 144).take (width 144)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .r12), 5⟩ := by
  rw [show (((text win).drop 144).take (width 144)) = [0x4c,0x89,0x64,0x24,0x30] by cases win <;> decide +kernel]
  rfl

theorem dec149 (win : Bool) : decode (((text win).drop 149).take (width 149)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 152), 9⟩ := by
  rw [show (((text win).drop 149).take (width 149)) = [0x48,0xc7,0x44,0x24,0x20,0x98,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec158 (win : Bool) : decode (((text win).drop 158).take (width 158)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 24), 9⟩ := by
  rw [show (((text win).drop 158).take (width 158)) = [0x48,0xc7,0x44,0x24,0x28,0x18,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec167 (win : Bool) : decode (((text win).drop 167).take (width 167)) = some ⟨.lea .q .rdi {base := some .rsp, disp := 56}, 5⟩ := by
  rw [show (((text win).drop 167).take (width 167)) = [0x48,0x8d,0x7c,0x24,0x38] by cases win <;> decide +kernel]
  rfl

theorem dec172 (win : Bool) : decode (((text win).drop 172).take (width 172)) = some ⟨.lea .q .rsi {base := some .rbp, disp := 320}, 7⟩ := by
  rw [show (((text win).drop 172).take (width 172)) = [0x48,0x8d,0xb5,0x40,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec179 (win : Bool) : decode (((text win).drop 179).take (width 179)) = some ⟨.mov .q (.reg .rdx) (.reg .r12), 3⟩ := by
  rw [show (((text win).drop 179).take (width 179)) = [0x4c,0x89,0xe2] by cases win <;> decide +kernel]
  rfl

theorem dec182 (win : Bool) : decode (((text win).drop 182).take (width 182)) = some ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ := by
  rw [show (((text win).drop 182).take (width 182)) = [0x48,0x89,0xf9] by cases win <;> decide +kernel]
  rfl

theorem dec185 (win : Bool) : decode (((text win).drop 185).take (width 185)) = some ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ := by
  rw [show (((text win).drop 185).take (width 185)) = [0x48,0x09,0xf1] by cases win <;> decide +kernel]
  rfl

theorem dec188 (win : Bool) : decode (((text win).drop 188).take (width 188)) = some ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ := by
  rw [show (((text win).drop 188).take (width 188)) = [0xf6,0xc1,0x07] by cases win <;> decide +kernel]
  rfl

theorem dec191 (win : Bool) : decode (((text win).drop 191).take (width 191)) = some ⟨.jcc .ne 51, 2⟩ := by
  rw [show (((text win).drop 191).take (width 191)) = [0x75,0x33] by cases win <;> decide +kernel]
  rfl

theorem dec193 (win : Bool) : decode (((text win).drop 193).take (width 193)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 240}) (.reg .rdx), 8⟩ := by
  rw [show (((text win).drop 193).take (width 193)) = [0x48,0x89,0x94,0x24,0xf0,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec201 (win : Bool) : decode (((text win).drop 201).take (width 201)) = some ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ := by
  rw [show (((text win).drop 201).take (width 201)) = [0x48,0x8d,0x0c,0x17] by cases win <;> decide +kernel]
  rfl

theorem dec205 (win : Bool) : decode (((text win).drop 205).take (width 205)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 248}) (.reg .rcx), 8⟩ := by
  rw [show (((text win).drop 205).take (width 205)) = [0x48,0x89,0x8c,0x24,0xf8,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec213 (win : Bool) : decode (((text win).drop 213).take (width 213)) = some ⟨.lea .q .rdx {base := some .rsp, disp := 240}, 8⟩ := by
  rw [show (((text win).drop 213).take (width 213)) = [0x48,0x8d,0x94,0x24,0xf0,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec221 (win : Bool) : decode (((text win).drop 221).take (width 221)) = some ⟨.call (.rel (-9522)), 5⟩ := by
  rw [show (((text win).drop 221).take (width 221)) = [0xe8,0xce,0xda,0xff,0xff] by cases win <;> decide +kernel]
  rfl

theorem dec226 (win : Bool) : decode (((text win).drop 226).take (width 226)) = some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 240}), 8⟩ := by
  rw [show (((text win).drop 226).take (width 226)) = [0x48,0x8b,0x94,0x24,0xf0,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec234 (win : Bool) : decode (((text win).drop 234).take (width 234)) = some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 248}), 8⟩ := by
  rw [show (((text win).drop 234).take (width 234)) = [0x48,0x8b,0x84,0x24,0xf8,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec242 (win : Bool) : decode (((text win).drop 242).take (width 242)) = some ⟨.jmp (.rel 8), 2⟩ := by
  rw [show (((text win).drop 242).take (width 242)) = [0xeb,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec244 (win : Bool) : decode (((text win).drop 244).take (width 244)) = some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ := by
  rw [show (((text win).drop 244).take (width 244)) = [0x48,0x89,0xd1] by cases win <;> decide +kernel]
  rfl

theorem dec247 (win : Bool) : decode (((text win).drop 247).take (width 247)) = some ⟨.repstrop .rep .movs .b, 2⟩ := by
  rw [show (((text win).drop 247).take (width 247)) = [0xf3,0xa4] by cases win <;> decide +kernel]
  rfl

theorem dec249 (win : Bool) : decode (((text win).drop 249).take (width 249)) = some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ := by
  rw [show (((text win).drop 249).take (width 249)) = [0x48,0x89,0xf8] by cases win <;> decide +kernel]
  rfl

theorem dec252 (win : Bool) : decode (((text win).drop 252).take (width 252)) = some ⟨.mov .b (.mem {base := some .rsp, disp := 190}) (.imm 18), 8⟩ := by
  rw [show (((text win).drop 252).take (width 252)) = [0xc6,0x84,0x24,0xbe,0x00,0x00,0x00,0x12] by cases win <;> decide +kernel]
  rfl

theorem dec260 (win : Bool) : decode (((text win).drop 260).take (width 260)) = some ⟨.mov .b (.mem {base := some .rsp, disp := 191}) (.imm 32), 8⟩ := by
  rw [show (((text win).drop 260).take (width 260)) = [0xc6,0x84,0x24,0xbf,0x00,0x00,0x00,0x20] by cases win <;> decide +kernel]
  rfl

theorem dec268 (win : Bool) : decode (((text win).drop 268).take (width 268)) = some ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩ := by
  rw [show (((text win).drop 268).take (width 268)) = [0x48,0x8d,0x7c,0x24,0x20] by cases win <;> decide +kernel]
  rfl

theorem dec273 (win : Bool) : decode (((text win).drop 273).take (width 273)) = some ⟨.lea .q .rsi {base := some .rsp, disp := 192}, 8⟩ := by
  rw [show (((text win).drop 273).take (width 273)) = [0x48,0x8d,0xb4,0x24,0xc0,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec281 (win : Bool) : decode (((text win).drop 281).take (width 281)) = some ⟨.call (.rel (disp win)), 5⟩ := by
  cases win <;> decide +kernel

theorem dec286 (win : Bool) : decode (((text win).drop 286).take (width 286)) = some ⟨.mov .d (.reg .r13) (.imm 34), 6⟩ := by
  rw [show (((text win).drop 286).take (width 286)) = [0x41,0xbd,0x22,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec292 (win : Bool) : decode (((text win).drop 292).take (width 292)) = some ⟨.lea .q .rdi {base := some .rsp, disp := 190}, 8⟩ := by
  rw [show (((text win).drop 292).take (width 292)) = [0x48,0x8d,0xbc,0x24,0xbe,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec300 (win : Bool) : decode (((text win).drop 300).take (width 300)) = some ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩ := by
  rw [show (((text win).drop 300).take (width 300)) = [0x4c,0x89,0xee] by cases win <;> decide +kernel]
  rfl

theorem dec303 (win : Bool) : decode (((text win).drop 303).take (width 303)) = some ⟨.lea .q .rdx {base := some .rbp, disp := 656}, 7⟩ := by
  rw [show (((text win).drop 303).take (width 303)) = [0x48,0x8d,0x95,0x90,0x02,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec310 (win : Bool) : decode (((text win).drop 310).take (width 310)) = some ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 648}), 7⟩ := by
  rw [show (((text win).drop 310).take (width 310)) = [0x48,0x8b,0x8d,0x88,0x02,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec317 (win : Bool) : decode (((text win).drop 317).take (width 317)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 256}) (.reg .rsi), 8⟩ := by
  rw [show (((text win).drop 317).take (width 317)) = [0x48,0x89,0xb4,0x24,0x00,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec325 (win : Bool) : decode (((text win).drop 325).take (width 325)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 264}) (.reg .rcx), 8⟩ := by
  rw [show (((text win).drop 325).take (width 325)) = [0x48,0x89,0x8c,0x24,0x08,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec333 (win : Bool) : decode (((text win).drop 333).take (width 333)) = some ⟨.lea .q .rsi {base := some .rsp, disp := 256}, 8⟩ := by
  rw [show (((text win).drop 333).take (width 333)) = [0x48,0x8d,0xb4,0x24,0x00,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec341 (win : Bool) : decode (((text win).drop 341).take (width 341)) = some ⟨.lea .q .rcx {base := some .rsp, disp := 264}, 8⟩ := by
  rw [show (((text win).drop 341).take (width 341)) = [0x48,0x8d,0x8c,0x24,0x08,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec349 (win : Bool) : decode (((text win).drop 349).take (width 349)) = some ⟨.lea .q .r8 {base := some .rsp, disp := 272}, 8⟩ := by
  rw [show (((text win).drop 349).take (width 349)) = [0x4c,0x8d,0x84,0x24,0x10,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec357 (win : Bool) : decode (((text win).drop 357).take (width 357)) = some ⟨.call (.rel (-2234)), 5⟩ := by
  rw [show (((text win).drop 357).take (width 357)) = [0xe8,0x46,0xf7,0xff,0xff] by cases win <;> decide +kernel]
  rfl

theorem dec362 (win : Bool) : decode (((text win).drop 362).take (width 362)) = some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 272}), 8⟩ := by
  rw [show (((text win).drop 362).take (width 362)) = [0x48,0x8b,0x84,0x24,0x10,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec370 (win : Bool) : decode (((text win).drop 370).take (width 370)) = some ⟨.bin .add .q (.reg .rsp) (.imm 296), 7⟩ := by
  rw [show (((text win).drop 370).take (width 370)) = [0x48,0x81,0xc4,0x28,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec377 (win : Bool) : decode (((text win).drop 377).take (width 377)) = some ⟨.pop .q (.reg .r15), 2⟩ := by
  rw [show (((text win).drop 377).take (width 377)) = [0x41,0x5f] by cases win <;> decide +kernel]
  rfl

theorem dec379 (win : Bool) : decode (((text win).drop 379).take (width 379)) = some ⟨.pop .q (.reg .r14), 2⟩ := by
  rw [show (((text win).drop 379).take (width 379)) = [0x41,0x5e] by cases win <;> decide +kernel]
  rfl

theorem dec381 (win : Bool) : decode (((text win).drop 381).take (width 381)) = some ⟨.pop .q (.reg .r13), 2⟩ := by
  rw [show (((text win).drop 381).take (width 381)) = [0x41,0x5d] by cases win <;> decide +kernel]
  rfl

theorem dec383 (win : Bool) : decode (((text win).drop 383).take (width 383)) = some ⟨.pop .q (.reg .r12), 2⟩ := by
  rw [show (((text win).drop 383).take (width 383)) = [0x41,0x5c] by cases win <;> decide +kernel]
  rfl

theorem dec385 (win : Bool) : decode (((text win).drop 385).take (width 385)) = some ⟨.pop .q (.reg .rbp), 1⟩ := by
  rw [show (((text win).drop 385).take (width 385)) = [0x5d] by cases win <;> decide +kernel]
  rfl

theorem dec386 (win : Bool) : decode (((text win).drop 386).take (width 386)) = some ⟨.pop .q (.reg .rbx), 1⟩ := by
  rw [show (((text win).drop 386).take (width 386)) = [0x5b] by cases win <;> decide +kernel]
  rfl

theorem dec387 (win : Bool) : decode (((text win).drop 387).take (width 387)) = some ⟨.ret, 1⟩ := by
  rw [show (((text win).drop 387).take (width 387)) = [0xc3] by cases win <;> decide +kernel]
  rfl

end Quic.PeerIDOk.X86_64
