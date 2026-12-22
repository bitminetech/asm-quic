import Expected.QuicFinishedMacX86Path

namespace Quic.FinishedMac.X86_64
open X86 Quic.FinishedMac.Registered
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
    some ⟨.bin .sub .q (.reg .rsp) (.imm 328), 7⟩ := by
  rw [show (((x86Image win).drop 10).take (width 10)) = [0x48,0x81,0xec,0x48,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec17 (win : Bool) : decode (((x86Image win).drop 17).take (width 17)) =
    some ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩ := by
  rw [show (((x86Image win).drop 17).take (width 17)) = [0x49,0x89,0xfc] by cases win <;> decide +kernel]
  rfl

theorem dec20 (win : Bool) : decode (((x86Image win).drop 20).take (width 20)) =
    some ⟨.mov .q (.reg .r13) (.reg .rsi), 3⟩ := by
  rw [show (((x86Image win).drop 20).take (width 20)) = [0x49,0x89,0xf5] by cases win <;> decide +kernel]
  rfl

theorem dec23 (win : Bool) : decode (((x86Image win).drop 23).take (width 23)) =
    some ⟨.mov .d (.reg .rax) (.imm 32), 5⟩ := by
  rw [show (((x86Image win).drop 23).take (width 23)) = [0xb8,0x20,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec28 (win : Bool) : decode (((x86Image win).drop 28).take (width 28)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax), 5⟩ := by
  rw [show (((x86Image win).drop 28).take (width 28)) = [0x48,0x89,0x44,0x24,0x30] by cases win <;> decide +kernel]
  rfl

theorem dec33 (win : Bool) : decode (((x86Image win).drop 33).take (width 33)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 56), 9⟩ := by
  rw [show (((x86Image win).drop 33).take (width 33)) = [0x48,0xc7,0x44,0x24,0x20,0x38,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec42 (win : Bool) : decode (((x86Image win).drop 42).take (width 42)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 24), 9⟩ := by
  rw [show (((x86Image win).drop 42).take (width 42)) = [0x48,0xc7,0x44,0x24,0x28,0x18,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec51 (win : Bool) : decode (((x86Image win).drop 51).take (width 51)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .rax), 5⟩ := by
  rw [show (((x86Image win).drop 51).take (width 51)) = [0x48,0x89,0x44,0x24,0x68] by cases win <;> decide +kernel]
  rfl

theorem dec56 (win : Bool) : decode (((x86Image win).drop 56).take (width 56)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.imm 56), 9⟩ := by
  rw [show (((x86Image win).drop 56).take (width 56)) = [0x48,0xc7,0x44,0x24,0x58,0x38,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec65 (win : Bool) : decode (((x86Image win).drop 65).take (width 65)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.imm 24), 9⟩ := by
  rw [show (((x86Image win).drop 65).take (width 65)) = [0x48,0xc7,0x44,0x24,0x60,0x18,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec74 (win : Bool) : decode (((x86Image win).drop 74).take (width 74)) =
    some ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩ := by
  rw [show (((x86Image win).drop 74).take (width 74)) = [0x4c,0x89,0xe7] by cases win <;> decide +kernel]
  rfl

theorem dec77 (win : Bool) : decode (((x86Image win).drop 77).take (width 77)) =
    some ⟨.lea .q .rsi {ripRel := true, disp := 18723}, 7⟩ := by
  rw [show (((x86Image win).drop 77).take (width 77)) = [0x48,0x8d,0x35,0x23,0x49,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec84 (win : Bool) : decode (((x86Image win).drop 84).take (width 84)) =
    some ⟨.mov .d (.reg .rdx) (.imm 8), 5⟩ := by
  rw [show (((x86Image win).drop 84).take (width 84)) = [0xba,0x08,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec89 (win : Bool) : decode (((x86Image win).drop 89).take (width 89)) =
    some ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ := by
  rw [show (((x86Image win).drop 89).take (width 89)) = [0x31,0xc9] by cases win <;> decide +kernel]
  rfl

theorem dec91 (win : Bool) : decode (((x86Image win).drop 91).take (width 91)) =
    some ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩ := by
  rw [show (((x86Image win).drop 91).take (width 91)) = [0x45,0x31,0xc0] by cases win <;> decide +kernel]
  rfl

theorem dec94 (win : Bool) : decode (((x86Image win).drop 94).take (width 94)) =
    some ⟨.mov .d (.reg .r9) (.imm 32), 6⟩ := by
  rw [show (((x86Image win).drop 94).take (width 94)) = [0x41,0xb9,0x20,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec100 (win : Bool) : decode (((x86Image win).drop 100).take (width 100)) =
    some ⟨.lea .q .r10 {base := some .rsp, disp := 56}, 5⟩ := by
  rw [show (((x86Image win).drop 100).take (width 100)) = [0x4c,0x8d,0x54,0x24,0x38] by cases win <;> decide +kernel]
  rfl

theorem dec105 (win : Bool) : decode (((x86Image win).drop 105).take (width 105)) =
    some ⟨.call (.rel (-18046)), 5⟩ := by
  rw [show (((x86Image win).drop 105).take (width 105)) = [0xe8,0x82,0xb9,0xff,0xff] by cases win <;> decide +kernel]
  rfl

theorem dec110 (win : Bool) : decode (((x86Image win).drop 110).take (width 110)) =
    some ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ := by
  rw [show (((x86Image win).drop 110).take (width 110)) = [0x48,0x89,0xef] by cases win <;> decide +kernel]
  rfl

theorem dec113 (win : Bool) : decode (((x86Image win).drop 113).take (width 113)) =
    some ⟨.call (.rel (-646)), 5⟩ := by
  rw [show (((x86Image win).drop 113).take (width 113)) = [0xe8,0x7a,0xfd,0xff,0xff] by cases win <;> decide +kernel]
  rfl

theorem dec118 (win : Bool) : decode (((x86Image win).drop 118).take (width 118)) =
    some ⟨.lea .q .rdi {base := some .rsp, disp := 112}, 5⟩ := by
  rw [show (((x86Image win).drop 118).take (width 118)) = [0x48,0x8d,0x7c,0x24,0x70] by cases win <;> decide +kernel]
  rfl

theorem dec123 (win : Bool) : decode (((x86Image win).drop 123).take (width 123)) =
    some ⟨.lea .q .rsi {base := some .rbp, disp := 616}, 7⟩ := by
  rw [show (((x86Image win).drop 123).take (width 123)) = [0x48,0x8d,0xb5,0x68,0x02,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec130 (win : Bool) : decode (((x86Image win).drop 130).take (width 130)) =
    some ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩ := by
  rw [show (((x86Image win).drop 130).take (width 130)) = [0xba,0x20,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec135 (win : Bool) : decode (((x86Image win).drop 135).take (width 135)) =
    some ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ := by
  rw [show (((x86Image win).drop 135).take (width 135)) = [0x48,0x89,0xf9] by cases win <;> decide +kernel]
  rfl

theorem dec138 (win : Bool) : decode (((x86Image win).drop 138).take (width 138)) =
    some ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ := by
  rw [show (((x86Image win).drop 138).take (width 138)) = [0x48,0x09,0xf1] by cases win <;> decide +kernel]
  rfl

theorem dec141 (win : Bool) : decode (((x86Image win).drop 141).take (width 141)) =
    some ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ := by
  rw [show (((x86Image win).drop 141).take (width 141)) = [0xf6,0xc1,0x07] by cases win <;> decide +kernel]
  rfl

theorem dec144 (win : Bool) : decode (((x86Image win).drop 144).take (width 144)) =
    some ⟨.jcc .ne 51, 2⟩ := by
  rw [show (((x86Image win).drop 144).take (width 144)) = [0x75,0x33] by cases win <;> decide +kernel]
  rfl

theorem dec146 (win : Bool) : decode (((x86Image win).drop 146).take (width 146)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 304}) (.reg .rdx), 8⟩ := by
  rw [show (((x86Image win).drop 146).take (width 146)) = [0x48,0x89,0x94,0x24,0x30,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec154 (win : Bool) : decode (((x86Image win).drop 154).take (width 154)) =
    some ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ := by
  rw [show (((x86Image win).drop 154).take (width 154)) = [0x48,0x8d,0x0c,0x17] by cases win <;> decide +kernel]
  rfl

theorem dec158 (win : Bool) : decode (((x86Image win).drop 158).take (width 158)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 312}) (.reg .rcx), 8⟩ := by
  rw [show (((x86Image win).drop 158).take (width 158)) = [0x48,0x89,0x8c,0x24,0x38,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec166 (win : Bool) : decode (((x86Image win).drop 166).take (width 166)) =
    some ⟨.lea .q .rdx {base := some .rsp, disp := 304}, 8⟩ := by
  rw [show (((x86Image win).drop 166).take (width 166)) = [0x48,0x8d,0x94,0x24,0x30,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec174 (win : Bool) : decode (((x86Image win).drop 174).take (width 174)) =
    some ⟨.call (.rel (-20339)), 5⟩ := by
  rw [show (((x86Image win).drop 174).take (width 174)) = [0xe8,0x8d,0xb0,0xff,0xff] by cases win <;> decide +kernel]
  rfl

theorem dec179 (win : Bool) : decode (((x86Image win).drop 179).take (width 179)) =
    some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 304}), 8⟩ := by
  rw [show (((x86Image win).drop 179).take (width 179)) = [0x48,0x8b,0x94,0x24,0x30,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec187 (win : Bool) : decode (((x86Image win).drop 187).take (width 187)) =
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 312}), 8⟩ := by
  rw [show (((x86Image win).drop 187).take (width 187)) = [0x48,0x8b,0x84,0x24,0x38,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec195 (win : Bool) : decode (((x86Image win).drop 195).take (width 195)) =
    some ⟨.jmp (.rel 8), 2⟩ := by
  rw [show (((x86Image win).drop 195).take (width 195)) = [0xeb,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec197 (win : Bool) : decode (((x86Image win).drop 197).take (width 197)) =
    some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ := by
  rw [show (((x86Image win).drop 197).take (width 197)) = [0x48,0x89,0xd1] by cases win <;> decide +kernel]
  rfl

theorem dec200 (win : Bool) : decode (((x86Image win).drop 200).take (width 200)) =
    some ⟨.repstrop .rep .movs .b, 2⟩ := by
  rw [show (((x86Image win).drop 200).take (width 200)) = [0xf3,0xa4] by cases win <;> decide +kernel]
  rfl

theorem dec202 (win : Bool) : decode (((x86Image win).drop 202).take (width 202)) =
    some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ := by
  rw [show (((x86Image win).drop 202).take (width 202)) = [0x48,0x89,0xf8] by cases win <;> decide +kernel]
  rfl

theorem dec205 (win : Bool) : decode (((x86Image win).drop 205).take (width 205)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 144}) (.imm 160), 12⟩ := by
  rw [show (((x86Image win).drop 205).take (width 205)) = [0x48,0xc7,0x84,0x24,0x90,0x00,0x00,0x00,0xa0,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec217 (win : Bool) : decode (((x86Image win).drop 217).take (width 217)) =
    some ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩ := by
  rw [show (((x86Image win).drop 217).take (width 217)) = [0x48,0x8d,0x7c,0x24,0x20] by cases win <;> decide +kernel]
  rfl

theorem dec222 (win : Bool) : decode (((x86Image win).drop 222).take (width 222)) =
    some ⟨.lea .q .rsi {base := some .rsp, disp := 88}, 5⟩ := by
  rw [show (((x86Image win).drop 222).take (width 222)) = [0x48,0x8d,0x74,0x24,0x58] by cases win <;> decide +kernel]
  rfl

theorem dec227 (win : Bool) : decode (((x86Image win).drop 227).take (width 227)) =
    some ⟨.lea .q .rdx {base := some .rsp, disp := 144}, 8⟩ := by
  rw [show (((x86Image win).drop 227).take (width 227)) = [0x48,0x8d,0x94,0x24,0x90,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec235 (win : Bool) : decode (((x86Image win).drop 235).take (width 235)) =
    some ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩ := by
  rw [show (((x86Image win).drop 235).take (width 235)) = [0x4c,0x89,0xe9] by cases win <;> decide +kernel]
  rfl

theorem dec238 (win : Bool) : decode (((x86Image win).drop 238).take (width 238)) =
    some (if win then ⟨.call (.rel (-60275)), 5⟩ else ⟨.call (.rel 57517), 5⟩) := by
  cases win <;> rfl

theorem dec243 (win : Bool) : decode (((x86Image win).drop 243).take (width 243)) =
    some ⟨.bin .add .q (.reg .rsp) (.imm 328), 7⟩ := by
  rw [show (((x86Image win).drop 243).take (width 243)) = [0x48,0x81,0xc4,0x48,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec250 (win : Bool) : decode (((x86Image win).drop 250).take (width 250)) =
    some ⟨.pop .q (.reg .r15), 2⟩ := by
  rw [show (((x86Image win).drop 250).take (width 250)) = [0x41,0x5f] by cases win <;> decide +kernel]
  rfl

theorem dec252 (win : Bool) : decode (((x86Image win).drop 252).take (width 252)) =
    some ⟨.pop .q (.reg .r14), 2⟩ := by
  rw [show (((x86Image win).drop 252).take (width 252)) = [0x41,0x5e] by cases win <;> decide +kernel]
  rfl

theorem dec254 (win : Bool) : decode (((x86Image win).drop 254).take (width 254)) =
    some ⟨.pop .q (.reg .r13), 2⟩ := by
  rw [show (((x86Image win).drop 254).take (width 254)) = [0x41,0x5d] by cases win <;> decide +kernel]
  rfl

theorem dec256 (win : Bool) : decode (((x86Image win).drop 256).take (width 256)) =
    some ⟨.pop .q (.reg .r12), 2⟩ := by
  rw [show (((x86Image win).drop 256).take (width 256)) = [0x41,0x5c] by cases win <;> decide +kernel]
  rfl

theorem dec258 (win : Bool) : decode (((x86Image win).drop 258).take (width 258)) =
    some ⟨.pop .q (.reg .rbp), 1⟩ := by
  rw [show (((x86Image win).drop 258).take (width 258)) = [0x5d] by cases win <;> decide +kernel]
  rfl

theorem dec259 (win : Bool) : decode (((x86Image win).drop 259).take (width 259)) =
    some ⟨.pop .q (.reg .rbx), 1⟩ := by
  rw [show (((x86Image win).drop 259).take (width 259)) = [0x5b] by cases win <;> decide +kernel]
  rfl

theorem dec260 (win : Bool) : decode (((x86Image win).drop 260).take (width 260)) =
    some ⟨.ret, 1⟩ := by
  rw [show (((x86Image win).drop 260).take (width 260)) = [0xc3] by cases win <;> decide +kernel]
  rfl

end Quic.FinishedMac.X86_64
