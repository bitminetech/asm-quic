import Expected.QuicExpandLabelX86Program

namespace Quic.ExpandLabel.X86_64
open X86 Quic.ExpandLabel.Registered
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
    some ⟨.bin .sub .q (.reg .rsp) (.imm 520), 7⟩ := by
  rw [show (((x86Image win).drop 10).take (width 10)) = [0x48,0x81,0xec,0x08,0x02,0x00,0x00] by cases win <;> decide +kernel]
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
    some ⟨.mov .q (.reg .r13) (.reg .rcx), 3⟩ := by
  rw [show (((x86Image win).drop 26).take (width 26)) = [0x49,0x89,0xcd] by cases win <;> decide +kernel]
  rfl

theorem dec29 (win : Bool) : decode (((x86Image win).drop 29).take (width 29)) =
    some ⟨.mov .q (.mem {base := some .rsp}) (.reg .r8), 4⟩ := by
  rw [show (((x86Image win).drop 29).take (width 29)) = [0x4c,0x89,0x04,0x24] by cases win <;> decide +kernel]
  rfl

theorem dec33 (win : Bool) : decode (((x86Image win).drop 33).take (width 33)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .r9), 5⟩ := by
  rw [show (((x86Image win).drop 33).take (width 33)) = [0x4c,0x89,0x4c,0x24,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec38 (win : Bool) : decode (((x86Image win).drop 38).take (width 38)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .r10), 5⟩ := by
  rw [show (((x86Image win).drop 38).take (width 38)) = [0x4c,0x89,0x54,0x24,0x10] by cases win <;> decide +kernel]
  rfl

theorem dec43 (win : Bool) : decode (((x86Image win).drop 43).take (width 43)) =
    some ⟨.mov .d (.reg .rax) (.imm 32), 5⟩ := by
  rw [show (((x86Image win).drop 43).take (width 43)) = [0xb8,0x20,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec48 (win : Bool) : decode (((x86Image win).drop 48).take (width 48)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax), 5⟩ := by
  rw [show (((x86Image win).drop 48).take (width 48)) = [0x48,0x89,0x44,0x24,0x30] by cases win <;> decide +kernel]
  rfl

theorem dec53 (win : Bool) : decode (((x86Image win).drop 53).take (width 53)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 56), 9⟩ := by
  rw [show (((x86Image win).drop 53).take (width 53)) = [0x48,0xc7,0x44,0x24,0x20,0x38,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec62 (win : Bool) : decode (((x86Image win).drop 62).take (width 62)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 24), 9⟩ := by
  rw [show (((x86Image win).drop 62).take (width 62)) = [0x48,0xc7,0x44,0x24,0x28,0x18,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec71 (win : Bool) : decode (((x86Image win).drop 71).take (width 71)) =
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx}), 3⟩ := by
  rw [show (((x86Image win).drop 71).take (width 71)) = [0x48,0x8b,0x03] by cases win <;> decide +kernel]
  rfl

theorem dec74 (win : Bool) : decode (((x86Image win).drop 74).take (width 74)) =
    some ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, disp := 8}), 4⟩ := by
  rw [show (((x86Image win).drop 74).take (width 74)) = [0x48,0x8b,0x4b,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec78 (win : Bool) : decode (((x86Image win).drop 78).take (width 78)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rax), 5⟩ := by
  rw [show (((x86Image win).drop 78).take (width 78)) = [0x48,0x89,0x44,0x24,0x38] by cases win <;> decide +kernel]
  rfl

theorem dec83 (win : Bool) : decode (((x86Image win).drop 83).take (width 83)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rcx), 5⟩ := by
  rw [show (((x86Image win).drop 83).take (width 83)) = [0x48,0x89,0x4c,0x24,0x40] by cases win <;> decide +kernel]
  rfl

theorem dec88 (win : Bool) : decode (((x86Image win).drop 88).take (width 88)) =
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 16}), 4⟩ := by
  rw [show (((x86Image win).drop 88).take (width 88)) = [0x48,0x8b,0x43,0x10] by cases win <;> decide +kernel]
  rfl

theorem dec92 (win : Bool) : decode (((x86Image win).drop 92).take (width 92)) =
    some ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, disp := 24}), 4⟩ := by
  rw [show (((x86Image win).drop 92).take (width 92)) = [0x48,0x8b,0x4b,0x18] by cases win <;> decide +kernel]
  rfl

theorem dec96 (win : Bool) : decode (((x86Image win).drop 96).take (width 96)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rax), 5⟩ := by
  rw [show (((x86Image win).drop 96).take (width 96)) = [0x48,0x89,0x44,0x24,0x48] by cases win <;> decide +kernel]
  rfl

theorem dec101 (win : Bool) : decode (((x86Image win).drop 101).take (width 101)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rcx), 5⟩ := by
  rw [show (((x86Image win).drop 101).take (width 101)) = [0x48,0x89,0x4c,0x24,0x50] by cases win <;> decide +kernel]
  rfl

theorem dec106 (win : Bool) : decode (((x86Image win).drop 106).take (width 106)) =
    some ⟨.lea .q .rax {base := some .rsp, disp := 112}, 5⟩ := by
  rw [show (((x86Image win).drop 106).take (width 106)) = [0x48,0x8d,0x44,0x24,0x70] by cases win <;> decide +kernel]
  rfl

theorem dec111 (win : Bool) : decode (((x86Image win).drop 111).take (width 111)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩ := by
  rw [show (((x86Image win).drop 111).take (width 111)) = [0x48,0x89,0x44,0x24,0x18] by cases win <;> decide +kernel]
  rfl

theorem dec116 (win : Bool) : decode (((x86Image win).drop 116).take (width 116)) =
    some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}), 5⟩ := by
  rw [show (((x86Image win).drop 116).take (width 116)) = [0x48,0x8b,0x4c,0x24,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec121 (win : Bool) : decode (((x86Image win).drop 121).take (width 121)) =
    some ⟨.mov .d (.reg .rdx) (.reg .rcx), 2⟩ := by
  rw [show (((x86Image win).drop 121).take (width 121)) = [0x89,0xca] by cases win <;> decide +kernel]
  rfl

theorem dec123 (win : Bool) : decode (((x86Image win).drop 123).take (width 123)) =
    some ⟨.shift .shr .d (.reg .rdx) (.imm8 8), 3⟩ := by
  rw [show (((x86Image win).drop 123).take (width 123)) = [0xc1,0xea,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec126 (win : Bool) : decode (((x86Image win).drop 126).take (width 126)) =
    some ⟨.mov .b (.mem {base := some .rax}) (.reg .rdx), 2⟩ := by
  rw [show (((x86Image win).drop 126).take (width 126)) = [0x88,0x10] by cases win <;> decide +kernel]
  rfl

theorem dec128 (win : Bool) : decode (((x86Image win).drop 128).take (width 128)) =
    some ⟨.mov .b (.mem {base := some .rax, disp := 1}) (.reg .rcx), 3⟩ := by
  rw [show (((x86Image win).drop 128).take (width 128)) = [0x88,0x48,0x01] by cases win <;> decide +kernel]
  rfl

theorem dec131 (win : Bool) : decode (((x86Image win).drop 131).take (width 131)) =
    some ⟨.lea .d .rdx {base := some .r12, disp := 6}, 5⟩ := by
  rw [show (((x86Image win).drop 131).take (width 131)) = [0x41,0x8d,0x54,0x24,0x06] by cases win <;> decide +kernel]
  rfl

theorem dec136 (win : Bool) : decode (((x86Image win).drop 136).take (width 136)) =
    some ⟨.mov .b (.mem {base := some .rax, disp := 2}) (.reg .rdx), 3⟩ := by
  rw [show (((x86Image win).drop 136).take (width 136)) = [0x88,0x50,0x02] by cases win <;> decide +kernel]
  rfl

theorem dec139 (win : Bool) : decode (((x86Image win).drop 139).take (width 139)) =
    some ⟨.mov .q (.reg .rdx) (.imm 35404245068916), 10⟩ := by
  rw [show (((x86Image win).drop 139).take (width 139)) = [0x48,0xba,0x74,0x6c,0x73,0x31,0x33,0x20,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec149 (win : Bool) : decode (((x86Image win).drop 149).take (width 149)) =
    some ⟨.mov .q (.mem {base := some .rax, disp := 3}) (.reg .rdx), 4⟩ := by
  rw [show (((x86Image win).drop 149).take (width 149)) = [0x48,0x89,0x50,0x03] by cases win <;> decide +kernel]
  rfl

theorem dec153 (win : Bool) : decode (((x86Image win).drop 153).take (width 153)) =
    some ⟨.lea .q .rdi {base := some .rax, disp := 9}, 4⟩ := by
  rw [show (((x86Image win).drop 153).take (width 153)) = [0x48,0x8d,0x78,0x09] by cases win <;> decide +kernel]
  rfl

theorem dec157 (win : Bool) : decode (((x86Image win).drop 157).take (width 157)) =
    some ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩ := by
  rw [show (((x86Image win).drop 157).take (width 157)) = [0x48,0x89,0xee] by cases win <;> decide +kernel]
  rfl

theorem dec160 (win : Bool) : decode (((x86Image win).drop 160).take (width 160)) =
    some ⟨.mov .q (.reg .rdx) (.reg .r12), 3⟩ := by
  rw [show (((x86Image win).drop 160).take (width 160)) = [0x4c,0x89,0xe2] by cases win <;> decide +kernel]
  rfl

theorem dec163 (win : Bool) : decode (((x86Image win).drop 163).take (width 163)) =
    some ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ := by
  rw [show (((x86Image win).drop 163).take (width 163)) = [0x48,0x89,0xf9] by cases win <;> decide +kernel]
  rfl

theorem dec166 (win : Bool) : decode (((x86Image win).drop 166).take (width 166)) =
    some ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ := by
  rw [show (((x86Image win).drop 166).take (width 166)) = [0x48,0x09,0xf1] by cases win <;> decide +kernel]
  rfl

theorem dec169 (win : Bool) : decode (((x86Image win).drop 169).take (width 169)) =
    some ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ := by
  rw [show (((x86Image win).drop 169).take (width 169)) = [0xf6,0xc1,0x07] by cases win <;> decide +kernel]
  rfl

theorem dec172 (win : Bool) : decode (((x86Image win).drop 172).take (width 172)) =
    some ⟨.jcc .ne 51, 2⟩ := by
  rw [show (((x86Image win).drop 172).take (width 172)) = [0x75,0x33] by cases win <;> decide +kernel]
  rfl

theorem dec174 (win : Bool) : decode (((x86Image win).drop 174).take (width 174)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 496}) (.reg .rdx), 8⟩ := by
  rw [show (((x86Image win).drop 174).take (width 174)) = [0x48,0x89,0x94,0x24,0xf0,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec182 (win : Bool) : decode (((x86Image win).drop 182).take (width 182)) =
    some ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ := by
  rw [show (((x86Image win).drop 182).take (width 182)) = [0x48,0x8d,0x0c,0x17] by cases win <;> decide +kernel]
  rfl

theorem dec186 (win : Bool) : decode (((x86Image win).drop 186).take (width 186)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 504}) (.reg .rcx), 8⟩ := by
  rw [show (((x86Image win).drop 186).take (width 186)) = [0x48,0x89,0x8c,0x24,0xf8,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec194 (win : Bool) : decode (((x86Image win).drop 194).take (width 194)) =
    some ⟨.lea .q .rdx {base := some .rsp, disp := 496}, 8⟩ := by
  rw [show (((x86Image win).drop 194).take (width 194)) = [0x48,0x8d,0x94,0x24,0xf0,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec202 (win : Bool) : decode (((x86Image win).drop 202).take (width 202)) =
    some ⟨.call (.rel (-2431)), 5⟩ := by
  rw [show (((x86Image win).drop 202).take (width 202)) = [0xe8,0x81,0xf6,0xff,0xff] by cases win <;> decide +kernel]
  rfl

theorem dec207 (win : Bool) : decode (((x86Image win).drop 207).take (width 207)) =
    some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 496}), 8⟩ := by
  rw [show (((x86Image win).drop 207).take (width 207)) = [0x48,0x8b,0x94,0x24,0xf0,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec215 (win : Bool) : decode (((x86Image win).drop 215).take (width 215)) =
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 504}), 8⟩ := by
  rw [show (((x86Image win).drop 215).take (width 215)) = [0x48,0x8b,0x84,0x24,0xf8,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec223 (win : Bool) : decode (((x86Image win).drop 223).take (width 223)) =
    some ⟨.jmp (.rel 8), 2⟩ := by
  rw [show (((x86Image win).drop 223).take (width 223)) = [0xeb,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec225 (win : Bool) : decode (((x86Image win).drop 225).take (width 225)) =
    some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ := by
  rw [show (((x86Image win).drop 225).take (width 225)) = [0x48,0x89,0xd1] by cases win <;> decide +kernel]
  rfl

theorem dec228 (win : Bool) : decode (((x86Image win).drop 228).take (width 228)) =
    some ⟨.repstrop .rep .movs .b, 2⟩ := by
  rw [show (((x86Image win).drop 228).take (width 228)) = [0xf3,0xa4] by cases win <;> decide +kernel]
  rfl

theorem dec230 (win : Bool) : decode (((x86Image win).drop 230).take (width 230)) =
    some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ := by
  rw [show (((x86Image win).drop 230).take (width 230)) = [0x48,0x89,0xf8] by cases win <;> decide +kernel]
  rfl

theorem dec233 (win : Bool) : decode (((x86Image win).drop 233).take (width 233)) =
    some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩ := by
  rw [show (((x86Image win).drop 233).take (width 233)) = [0x48,0x8b,0x0c,0x24] by cases win <;> decide +kernel]
  rfl

theorem dec237 (win : Bool) : decode (((x86Image win).drop 237).take (width 237)) =
    some ⟨.mov .b (.mem {base := some .rax}) (.reg .rcx), 2⟩ := by
  rw [show (((x86Image win).drop 237).take (width 237)) = [0x88,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec239 (win : Bool) : decode (((x86Image win).drop 239).take (width 239)) =
    some ⟨.lea .q .rdi {base := some .rax, disp := 1}, 4⟩ := by
  rw [show (((x86Image win).drop 239).take (width 239)) = [0x48,0x8d,0x78,0x01] by cases win <;> decide +kernel]
  rfl

theorem dec243 (win : Bool) : decode (((x86Image win).drop 243).take (width 243)) =
    some ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩ := by
  rw [show (((x86Image win).drop 243).take (width 243)) = [0x4c,0x89,0xee] by cases win <;> decide +kernel]
  rfl

theorem dec246 (win : Bool) : decode (((x86Image win).drop 246).take (width 246)) =
    some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp}), 4⟩ := by
  rw [show (((x86Image win).drop 246).take (width 246)) = [0x48,0x8b,0x14,0x24] by cases win <;> decide +kernel]
  rfl

theorem dec250 (win : Bool) : decode (((x86Image win).drop 250).take (width 250)) =
    some ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ := by
  rw [show (((x86Image win).drop 250).take (width 250)) = [0x48,0x89,0xf9] by cases win <;> decide +kernel]
  rfl

theorem dec253 (win : Bool) : decode (((x86Image win).drop 253).take (width 253)) =
    some ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ := by
  rw [show (((x86Image win).drop 253).take (width 253)) = [0x48,0x09,0xf1] by cases win <;> decide +kernel]
  rfl

theorem dec256 (win : Bool) : decode (((x86Image win).drop 256).take (width 256)) =
    some ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ := by
  rw [show (((x86Image win).drop 256).take (width 256)) = [0xf6,0xc1,0x07] by cases win <;> decide +kernel]
  rfl

theorem dec259 (win : Bool) : decode (((x86Image win).drop 259).take (width 259)) =
    some ⟨.jcc .ne 51, 2⟩ := by
  rw [show (((x86Image win).drop 259).take (width 259)) = [0x75,0x33] by cases win <;> decide +kernel]
  rfl

theorem dec261 (win : Bool) : decode (((x86Image win).drop 261).take (width 261)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 496}) (.reg .rdx), 8⟩ := by
  rw [show (((x86Image win).drop 261).take (width 261)) = [0x48,0x89,0x94,0x24,0xf0,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec269 (win : Bool) : decode (((x86Image win).drop 269).take (width 269)) =
    some ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ := by
  rw [show (((x86Image win).drop 269).take (width 269)) = [0x48,0x8d,0x0c,0x17] by cases win <;> decide +kernel]
  rfl

theorem dec273 (win : Bool) : decode (((x86Image win).drop 273).take (width 273)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 504}) (.reg .rcx), 8⟩ := by
  rw [show (((x86Image win).drop 273).take (width 273)) = [0x48,0x89,0x8c,0x24,0xf8,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec281 (win : Bool) : decode (((x86Image win).drop 281).take (width 281)) =
    some ⟨.lea .q .rdx {base := some .rsp, disp := 496}, 8⟩ := by
  rw [show (((x86Image win).drop 281).take (width 281)) = [0x48,0x8d,0x94,0x24,0xf0,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec289 (win : Bool) : decode (((x86Image win).drop 289).take (width 289)) =
    some ⟨.call (.rel (-2518)), 5⟩ := by
  rw [show (((x86Image win).drop 289).take (width 289)) = [0xe8,0x2a,0xf6,0xff,0xff] by cases win <;> decide +kernel]
  rfl

theorem dec294 (win : Bool) : decode (((x86Image win).drop 294).take (width 294)) =
    some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 496}), 8⟩ := by
  rw [show (((x86Image win).drop 294).take (width 294)) = [0x48,0x8b,0x94,0x24,0xf0,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec302 (win : Bool) : decode (((x86Image win).drop 302).take (width 302)) =
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 504}), 8⟩ := by
  rw [show (((x86Image win).drop 302).take (width 302)) = [0x48,0x8b,0x84,0x24,0xf8,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec310 (win : Bool) : decode (((x86Image win).drop 310).take (width 310)) =
    some ⟨.jmp (.rel 8), 2⟩ := by
  rw [show (((x86Image win).drop 310).take (width 310)) = [0xeb,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec312 (win : Bool) : decode (((x86Image win).drop 312).take (width 312)) =
    some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ := by
  rw [show (((x86Image win).drop 312).take (width 312)) = [0x48,0x89,0xd1] by cases win <;> decide +kernel]
  rfl

theorem dec315 (win : Bool) : decode (((x86Image win).drop 315).take (width 315)) =
    some ⟨.repstrop .rep .movs .b, 2⟩ := by
  rw [show (((x86Image win).drop 315).take (width 315)) = [0xf3,0xa4] by cases win <;> decide +kernel]
  rfl

theorem dec317 (win : Bool) : decode (((x86Image win).drop 317).take (width 317)) =
    some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ := by
  rw [show (((x86Image win).drop 317).take (width 317)) = [0x48,0x89,0xf8] by cases win <;> decide +kernel]
  rfl

theorem dec320 (win : Bool) : decode (((x86Image win).drop 320).take (width 320)) =
    some ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩ := by
  rw [show (((x86Image win).drop 320).take (width 320)) = [0x48,0x2b,0x44,0x24,0x18] by cases win <;> decide +kernel]
  rfl

theorem dec325 (win : Bool) : decode (((x86Image win).drop 325).take (width 325)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .rax), 5⟩ := by
  rw [show (((x86Image win).drop 325).take (width 325)) = [0x48,0x89,0x44,0x24,0x68] by cases win <;> decide +kernel]
  rfl

theorem dec330 (win : Bool) : decode (((x86Image win).drop 330).take (width 330)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.imm 104), 9⟩ := by
  rw [show (((x86Image win).drop 330).take (width 330)) = [0x48,0xc7,0x44,0x24,0x58,0x68,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec339 (win : Bool) : decode (((x86Image win).drop 339).take (width 339)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.imm 24), 9⟩ := by
  rw [show (((x86Image win).drop 339).take (width 339)) = [0x48,0xc7,0x44,0x24,0x60,0x18,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec348 (win : Bool) : decode (((x86Image win).drop 348).take (width 348)) =
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩ := by
  rw [show (((x86Image win).drop 348).take (width 348)) = [0x48,0x8b,0x44,0x24,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec353 (win : Bool) : decode (((x86Image win).drop 353).take (width 353)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 192}) (.reg .rax), 8⟩ := by
  rw [show (((x86Image win).drop 353).take (width 353)) = [0x48,0x89,0x84,0x24,0xc0,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec361 (win : Bool) : decode (((x86Image win).drop 361).take (width 361)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 200}) (.imm 208), 12⟩ := by
  rw [show (((x86Image win).drop 361).take (width 361)) = [0x48,0xc7,0x84,0x24,0xc8,0x00,0x00,0x00,0xd0,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec373 (win : Bool) : decode (((x86Image win).drop 373).take (width 373)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 408}) (.imm 88), 12⟩ := by
  rw [show (((x86Image win).drop 373).take (width 373)) = [0x48,0xc7,0x84,0x24,0x98,0x01,0x00,0x00,0x58,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec385 (win : Bool) : decode (((x86Image win).drop 385).take (width 385)) =
    some ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩ := by
  rw [show (((x86Image win).drop 385).take (width 385)) = [0x48,0x8d,0x7c,0x24,0x20] by cases win <;> decide +kernel]
  rfl

theorem dec390 (win : Bool) : decode (((x86Image win).drop 390).take (width 390)) =
    some ⟨.lea .q .rsi {base := some .rsp, disp := 88}, 5⟩ := by
  rw [show (((x86Image win).drop 390).take (width 390)) = [0x48,0x8d,0x74,0x24,0x58] by cases win <;> decide +kernel]
  rfl

theorem dec395 (win : Bool) : decode (((x86Image win).drop 395).take (width 395)) =
    some ⟨.lea .q .rdx {base := some .rsp, disp := 192}, 8⟩ := by
  rw [show (((x86Image win).drop 395).take (width 395)) = [0x48,0x8d,0x94,0x24,0xc0,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec403 (win : Bool) : decode (((x86Image win).drop 403).take (width 403)) =
    some ⟨.lea .q .rcx {base := some .rsp, disp := 200}, 8⟩ := by
  rw [show (((x86Image win).drop 403).take (width 403)) = [0x48,0x8d,0x8c,0x24,0xc8,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec411 (win : Bool) : decode (((x86Image win).drop 411).take (width 411)) =
    some ⟨.lea .q .r8 {base := some .rsp, disp := 408}, 8⟩ := by
  rw [show (((x86Image win).drop 411).take (width 411)) = [0x4c,0x8d,0x84,0x24,0x98,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec419 (win : Bool) : decode (((x86Image win).drop 419).take (width 419)) =
    some ⟨.call (.rel (if win then (-42232) else 75560)), 5⟩ := by
  rw [show (((x86Image win).drop 419).take (width 419)) = (if win then [0xe8,0x08,0x5b,0xff,0xff] else [0xe8,0x28,0x27,0x01,0x00]) by cases win <;> decide +kernel]
  cases win <;> rfl

theorem dec424 (win : Bool) : decode (((x86Image win).drop 424).take (width 424)) =
    some ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 16}), 5⟩ := by
  rw [show (((x86Image win).drop 424).take (width 424)) = [0x48,0x8b,0x7c,0x24,0x10] by cases win <;> decide +kernel]
  rfl

theorem dec429 (win : Bool) : decode (((x86Image win).drop 429).take (width 429)) =
    some ⟨.lea .q .rsi {base := some .rsp, disp := 432}, 8⟩ := by
  rw [show (((x86Image win).drop 429).take (width 429)) = [0x48,0x8d,0xb4,0x24,0xb0,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec437 (win : Bool) : decode (((x86Image win).drop 437).take (width 437)) =
    some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 8}), 5⟩ := by
  rw [show (((x86Image win).drop 437).take (width 437)) = [0x48,0x8b,0x54,0x24,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec442 (win : Bool) : decode (((x86Image win).drop 442).take (width 442)) =
    some ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ := by
  rw [show (((x86Image win).drop 442).take (width 442)) = [0x48,0x89,0xf9] by cases win <;> decide +kernel]
  rfl

theorem dec445 (win : Bool) : decode (((x86Image win).drop 445).take (width 445)) =
    some ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ := by
  rw [show (((x86Image win).drop 445).take (width 445)) = [0x48,0x09,0xf1] by cases win <;> decide +kernel]
  rfl

theorem dec448 (win : Bool) : decode (((x86Image win).drop 448).take (width 448)) =
    some ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ := by
  rw [show (((x86Image win).drop 448).take (width 448)) = [0xf6,0xc1,0x07] by cases win <;> decide +kernel]
  rfl

theorem dec451 (win : Bool) : decode (((x86Image win).drop 451).take (width 451)) =
    some ⟨.jcc .ne 51, 2⟩ := by
  rw [show (((x86Image win).drop 451).take (width 451)) = [0x75,0x33] by cases win <;> decide +kernel]
  rfl

theorem dec453 (win : Bool) : decode (((x86Image win).drop 453).take (width 453)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 496}) (.reg .rdx), 8⟩ := by
  rw [show (((x86Image win).drop 453).take (width 453)) = [0x48,0x89,0x94,0x24,0xf0,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec461 (win : Bool) : decode (((x86Image win).drop 461).take (width 461)) =
    some ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ := by
  rw [show (((x86Image win).drop 461).take (width 461)) = [0x48,0x8d,0x0c,0x17] by cases win <;> decide +kernel]
  rfl

theorem dec465 (win : Bool) : decode (((x86Image win).drop 465).take (width 465)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 504}) (.reg .rcx), 8⟩ := by
  rw [show (((x86Image win).drop 465).take (width 465)) = [0x48,0x89,0x8c,0x24,0xf8,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec473 (win : Bool) : decode (((x86Image win).drop 473).take (width 473)) =
    some ⟨.lea .q .rdx {base := some .rsp, disp := 496}, 8⟩ := by
  rw [show (((x86Image win).drop 473).take (width 473)) = [0x48,0x8d,0x94,0x24,0xf0,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec481 (win : Bool) : decode (((x86Image win).drop 481).take (width 481)) =
    some ⟨.call (.rel (-2710)), 5⟩ := by
  rw [show (((x86Image win).drop 481).take (width 481)) = [0xe8,0x6a,0xf5,0xff,0xff] by cases win <;> decide +kernel]
  rfl

theorem dec486 (win : Bool) : decode (((x86Image win).drop 486).take (width 486)) =
    some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 496}), 8⟩ := by
  rw [show (((x86Image win).drop 486).take (width 486)) = [0x48,0x8b,0x94,0x24,0xf0,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec494 (win : Bool) : decode (((x86Image win).drop 494).take (width 494)) =
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 504}), 8⟩ := by
  rw [show (((x86Image win).drop 494).take (width 494)) = [0x48,0x8b,0x84,0x24,0xf8,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec502 (win : Bool) : decode (((x86Image win).drop 502).take (width 502)) =
    some ⟨.jmp (.rel 8), 2⟩ := by
  rw [show (((x86Image win).drop 502).take (width 502)) = [0xeb,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec504 (win : Bool) : decode (((x86Image win).drop 504).take (width 504)) =
    some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ := by
  rw [show (((x86Image win).drop 504).take (width 504)) = [0x48,0x89,0xd1] by cases win <;> decide +kernel]
  rfl

theorem dec507 (win : Bool) : decode (((x86Image win).drop 507).take (width 507)) =
    some ⟨.repstrop .rep .movs .b, 2⟩ := by
  rw [show (((x86Image win).drop 507).take (width 507)) = [0xf3,0xa4] by cases win <;> decide +kernel]
  rfl

theorem dec509 (win : Bool) : decode (((x86Image win).drop 509).take (width 509)) =
    some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ := by
  rw [show (((x86Image win).drop 509).take (width 509)) = [0x48,0x89,0xf8] by cases win <;> decide +kernel]
  rfl

theorem dec512 (win : Bool) : decode (((x86Image win).drop 512).take (width 512)) =
    some ⟨.bin .add .q (.reg .rsp) (.imm 520), 7⟩ := by
  rw [show (((x86Image win).drop 512).take (width 512)) = [0x48,0x81,0xc4,0x08,0x02,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec519 (win : Bool) : decode (((x86Image win).drop 519).take (width 519)) =
    some ⟨.pop .q (.reg .r15), 2⟩ := by
  rw [show (((x86Image win).drop 519).take (width 519)) = [0x41,0x5f] by cases win <;> decide +kernel]
  rfl

theorem dec521 (win : Bool) : decode (((x86Image win).drop 521).take (width 521)) =
    some ⟨.pop .q (.reg .r14), 2⟩ := by
  rw [show (((x86Image win).drop 521).take (width 521)) = [0x41,0x5e] by cases win <;> decide +kernel]
  rfl

theorem dec523 (win : Bool) : decode (((x86Image win).drop 523).take (width 523)) =
    some ⟨.pop .q (.reg .r13), 2⟩ := by
  rw [show (((x86Image win).drop 523).take (width 523)) = [0x41,0x5d] by cases win <;> decide +kernel]
  rfl

theorem dec525 (win : Bool) : decode (((x86Image win).drop 525).take (width 525)) =
    some ⟨.pop .q (.reg .r12), 2⟩ := by
  rw [show (((x86Image win).drop 525).take (width 525)) = [0x41,0x5c] by cases win <;> decide +kernel]
  rfl

theorem dec527 (win : Bool) : decode (((x86Image win).drop 527).take (width 527)) =
    some ⟨.pop .q (.reg .rbp), 1⟩ := by
  rw [show (((x86Image win).drop 527).take (width 527)) = [0x5d] by cases win <;> decide +kernel]
  rfl

theorem dec528 (win : Bool) : decode (((x86Image win).drop 528).take (width 528)) =
    some ⟨.pop .q (.reg .rbx), 1⟩ := by
  rw [show (((x86Image win).drop 528).take (width 528)) = [0x5b] by cases win <;> decide +kernel]
  rfl

theorem dec529 (win : Bool) : decode (((x86Image win).drop 529).take (width 529)) =
    some ⟨.ret, 1⟩ := by
  rw [show (((x86Image win).drop 529).take (width 529)) = [0xc3] by cases win <;> decide +kernel]
  rfl

end Quic.ExpandLabel.X86_64
