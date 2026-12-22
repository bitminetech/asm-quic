import Expected.QuicOnFinX86Path

namespace Quic.OnFin.X86_64
open X86 Quic.OnFin.Registered
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

theorem dec0 : decode (((x86Image).drop 0).take (width 0)) =
    some ⟨.push .q (.reg .rbx), 1⟩ := by
  rw [show (((x86Image).drop 0).take (width 0)) = [0x53] by decide +kernel]
  rfl

theorem dec1 : decode (((x86Image).drop 1).take (width 1)) =
    some ⟨.push .q (.reg .rbp), 1⟩ := by
  rw [show (((x86Image).drop 1).take (width 1)) = [0x55] by decide +kernel]
  rfl

theorem dec2 : decode (((x86Image).drop 2).take (width 2)) =
    some ⟨.push .q (.reg .r12), 2⟩ := by
  rw [show (((x86Image).drop 2).take (width 2)) = [0x41,0x54] by decide +kernel]
  rfl

theorem dec4 : decode (((x86Image).drop 4).take (width 4)) =
    some ⟨.push .q (.reg .r13), 2⟩ := by
  rw [show (((x86Image).drop 4).take (width 4)) = [0x41,0x55] by decide +kernel]
  rfl

theorem dec6 : decode (((x86Image).drop 6).take (width 6)) =
    some ⟨.push .q (.reg .r14), 2⟩ := by
  rw [show (((x86Image).drop 6).take (width 6)) = [0x41,0x56] by decide +kernel]
  rfl

theorem dec8 : decode (((x86Image).drop 8).take (width 8)) =
    some ⟨.push .q (.reg .r15), 2⟩ := by
  rw [show (((x86Image).drop 8).take (width 8)) = [0x41,0x57] by decide +kernel]
  rfl

theorem dec10 : decode (((x86Image).drop 10).take (width 10)) =
    some ⟨.bin .sub .q (.reg .rsp) (.imm 120), 4⟩ := by
  rw [show (((x86Image).drop 10).take (width 10)) = [0x48,0x83,0xec,0x78] by decide +kernel]
  rfl

theorem dec14 : decode (((x86Image).drop 14).take (width 14)) =
    some ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩ := by
  rw [show (((x86Image).drop 14).take (width 14)) = [0x49,0x89,0xfc] by decide +kernel]
  rfl

theorem dec17 : decode (((x86Image).drop 17).take (width 17)) =
    some ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩ := by
  rw [show (((x86Image).drop 17).take (width 17)) = [0x48,0x89,0xf0] by decide +kernel]
  rfl

theorem dec20 : decode (((x86Image).drop 20).take (width 20)) =
    some ⟨.bin .sub .q (.reg .rax) (.reg .rdi), 3⟩ := by
  rw [show (((x86Image).drop 20).take (width 20)) = [0x48,0x29,0xf8] by decide +kernel]
  rfl

theorem dec23 : decode (((x86Image).drop 23).take (width 23)) =
    some ⟨.bin .cmp .q (.reg .rax) (.imm 32), 4⟩ := by
  rw [show (((x86Image).drop 23).take (width 23)) = [0x48,0x83,0xf8,0x20] by decide +kernel]
  rfl

theorem dec27 : decode (((x86Image).drop 27).take (width 27)) =
    some ⟨.jcc .ne 164, 6⟩ := by
  rw [show (((x86Image).drop 27).take (width 27)) = [0x0f,0x85,0xa4,0x00,0x00,0x00] by decide +kernel]
  rfl

theorem dec33 : decode (((x86Image).drop 33).take (width 33)) =
    some ⟨.mov .q (.reg .rbx) (.mem {base := some .rbp, disp := 616}), 7⟩ := by
  rw [show (((x86Image).drop 33).take (width 33)) = [0x48,0x8b,0x9d,0x68,0x02,0x00,0x00] by decide +kernel]
  rfl

theorem dec40 : decode (((x86Image).drop 40).take (width 40)) =
    some ⟨.mov .q (.reg .r13) (.mem {base := some .rbp, disp := 624}), 7⟩ := by
  rw [show (((x86Image).drop 40).take (width 40)) = [0x4c,0x8b,0xad,0x70,0x02,0x00,0x00] by decide +kernel]
  rfl

theorem dec47 : decode (((x86Image).drop 47).take (width 47)) =
    some ⟨.mov .q (.reg .r14) (.mem {base := some .rbp, disp := 632}), 7⟩ := by
  rw [show (((x86Image).drop 47).take (width 47)) = [0x4c,0x8b,0xb5,0x78,0x02,0x00,0x00] by decide +kernel]
  rfl

theorem dec54 : decode (((x86Image).drop 54).take (width 54)) =
    some ⟨.mov .q (.reg .r15) (.mem {base := some .rbp, disp := 640}), 7⟩ := by
  rw [show (((x86Image).drop 54).take (width 54)) = [0x4c,0x8b,0xbd,0x80,0x02,0x00,0x00] by decide +kernel]
  rfl

theorem dec61 : decode (((x86Image).drop 61).take (width 61)) =
    some ⟨.mov .q (.reg .rdi) (.reg .rdx), 3⟩ := by
  rw [show (((x86Image).drop 61).take (width 61)) = [0x48,0x89,0xd7] by decide +kernel]
  rfl

theorem dec64 : decode (((x86Image).drop 64).take (width 64)) =
    some ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ := by
  rw [show (((x86Image).drop 64).take (width 64)) = [0x48,0x8d,0x74,0x24,0x20] by decide +kernel]
  rfl

theorem dec69 : decode (((x86Image).drop 69).take (width 69)) =
    some ⟨.call (.rel (-11754)), 5⟩ := by
  rw [show (((x86Image).drop 69).take (width 69)) = [0xe8,0x16,0xd2,0xff,0xff] by decide +kernel]
  rfl

theorem dec74 : decode (((x86Image).drop 74).take (width 74)) =
    some ⟨.mov .q (.mem {base := some .rbp, disp := 616}) (.reg .rbx), 7⟩ := by
  rw [show (((x86Image).drop 74).take (width 74)) = [0x48,0x89,0x9d,0x68,0x02,0x00,0x00] by decide +kernel]
  rfl

theorem dec81 : decode (((x86Image).drop 81).take (width 81)) =
    some ⟨.mov .q (.mem {base := some .rbp, disp := 624}) (.reg .r13), 7⟩ := by
  rw [show (((x86Image).drop 81).take (width 81)) = [0x4c,0x89,0xad,0x70,0x02,0x00,0x00] by decide +kernel]
  rfl

theorem dec88 : decode (((x86Image).drop 88).take (width 88)) =
    some ⟨.mov .q (.mem {base := some .rbp, disp := 632}) (.reg .r14), 7⟩ := by
  rw [show (((x86Image).drop 88).take (width 88)) = [0x4c,0x89,0xb5,0x78,0x02,0x00,0x00] by decide +kernel]
  rfl

theorem dec95 : decode (((x86Image).drop 95).take (width 95)) =
    some ⟨.mov .q (.mem {base := some .rbp, disp := 640}) (.reg .r15), 7⟩ := by
  rw [show (((x86Image).drop 95).take (width 95)) = [0x4c,0x89,0xbd,0x80,0x02,0x00,0x00] by decide +kernel]
  rfl

theorem dec102 : decode (((x86Image).drop 102).take (width 102)) =
    some ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩ := by
  rw [show (((x86Image).drop 102).take (width 102)) = [0x4c,0x89,0xe7] by decide +kernel]
  rfl

theorem dec105 : decode (((x86Image).drop 105).take (width 105)) =
    some ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ := by
  rw [show (((x86Image).drop 105).take (width 105)) = [0x48,0x8d,0x74,0x24,0x20] by decide +kernel]
  rfl

theorem dec110 : decode (((x86Image).drop 110).take (width 110)) =
    some ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ := by
  rw [show (((x86Image).drop 110).take (width 110)) = [0x31,0xc9] by decide +kernel]
  rfl

theorem dec112 : decode (((x86Image).drop 112).take (width 112)) =
    some ⟨.movx .zero .d .b .r10 (.mem {base := some .rdi, index := some .rcx}), 5⟩ := by
  rw [show (((x86Image).drop 112).take (width 112)) = [0x44,0x0f,0xb6,0x14,0x0f] by decide +kernel]
  rfl

theorem dec117 : decode (((x86Image).drop 117).take (width 117)) =
    some ⟨.mov .b (.mem {base := some .rsp, index := some .rcx, disp := 64}) (.reg .r10), 5⟩ := by
  rw [show (((x86Image).drop 117).take (width 117)) = [0x44,0x88,0x54,0x0c,0x40] by decide +kernel]
  rfl

theorem dec122 : decode (((x86Image).drop 122).take (width 122)) =
    some ⟨.un .inc .q (.reg .rcx), 3⟩ := by
  rw [show (((x86Image).drop 122).take (width 122)) = [0x48,0xff,0xc1] by decide +kernel]
  rfl

theorem dec125 : decode (((x86Image).drop 125).take (width 125)) =
    some ⟨.bin .cmp .q (.reg .rcx) (.imm 32), 4⟩ := by
  rw [show (((x86Image).drop 125).take (width 125)) = [0x48,0x83,0xf9,0x20] by decide +kernel]
  rfl

theorem dec129 : decode (((x86Image).drop 129).take (width 129)) =
    some ⟨.jcc .b (-19), 2⟩ := by
  rw [show (((x86Image).drop 129).take (width 129)) = [0x72,0xed] by decide +kernel]
  rfl

theorem dec131 : decode (((x86Image).drop 131).take (width 131)) =
    some ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩ := by
  rw [show (((x86Image).drop 131).take (width 131)) = [0x45,0x31,0xd2] by decide +kernel]
  rfl

theorem dec134 : decode (((x86Image).drop 134).take (width 134)) =
    some ⟨.lea .q .rdi {base := some .rsp, disp := 64}, 5⟩ := by
  rw [show (((x86Image).drop 134).take (width 134)) = [0x48,0x8d,0x7c,0x24,0x40] by decide +kernel]
  rfl

theorem dec139 : decode (((x86Image).drop 139).take (width 139)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.imm 32), 9⟩ := by
  rw [show (((x86Image).drop 139).take (width 139)) = [0x48,0xc7,0x44,0x24,0x60,0x20,0x00,0x00,0x00] by decide +kernel]
  rfl

theorem dec148 : decode (((x86Image).drop 148).take (width 148)) =
    some ⟨.lea .q .rdx {base := some .rsp, disp := 96}, 5⟩ := by
  rw [show (((x86Image).drop 148).take (width 148)) = [0x48,0x8d,0x54,0x24,0x60] by decide +kernel]
  rfl

theorem dec153 : decode (((x86Image).drop 153).take (width 153)) =
    some ⟨.lea .q .rcx {base := some .rsp, disp := 104}, 5⟩ := by
  rw [show (((x86Image).drop 153).take (width 153)) = [0x48,0x8d,0x4c,0x24,0x68] by decide +kernel]
  rfl

theorem dec158 : decode (((x86Image).drop 158).take (width 158)) =
    some ⟨.call (.rel (-31971)), 5⟩ := by
  rw [show (((x86Image).drop 158).take (width 158)) = [0xe8,0x1d,0x83,0xff,0xff] by decide +kernel]
  rfl

theorem dec163 : decode (((x86Image).drop 163).take (width 163)) =
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 104}), 5⟩ := by
  rw [show (((x86Image).drop 163).take (width 163)) = [0x48,0x8b,0x44,0x24,0x68] by decide +kernel]
  rfl

theorem dec168 : decode (((x86Image).drop 168).take (width 168)) =
    some ⟨.bin .sub .d (.reg .rax) (.imm 1), 3⟩ := by
  rw [show (((x86Image).drop 168).take (width 168)) = [0x83,0xe8,0x01] by decide +kernel]
  rfl

theorem dec171 : decode (((x86Image).drop 171).take (width 171)) =
    some ⟨.mov .d (.reg .rcx) (.imm 8), 5⟩ := by
  rw [show (((x86Image).drop 171).take (width 171)) = [0xb9,0x08,0x00,0x00,0x00] by decide +kernel]
  rfl

theorem dec176 : decode (((x86Image).drop 176).take (width 176)) =
    some ⟨.mov .q (.mem {base := some .rsp, index := some .rcx, scale := .s8, disp := 24}) (.imm 0), 9⟩ := by
  rw [show (((x86Image).drop 176).take (width 176)) = [0x48,0xc7,0x44,0xcc,0x18,0x00,0x00,0x00,0x00] by decide +kernel]
  rfl

theorem dec185 : decode (((x86Image).drop 185).take (width 185)) =
    some ⟨.un .dec .q (.reg .rcx), 3⟩ := by
  rw [show (((x86Image).drop 185).take (width 185)) = [0x48,0xff,0xc9] by decide +kernel]
  rfl

theorem dec188 : decode (((x86Image).drop 188).take (width 188)) =
    some ⟨.jcc .ne (-14), 2⟩ := by
  rw [show (((x86Image).drop 188).take (width 188)) = [0x75,0xf2] by decide +kernel]
  rfl

theorem dec190 : decode (((x86Image).drop 190).take (width 190)) =
    some ⟨.bin .and .d (.reg .rax) (.imm 307), 5⟩ := by
  rw [show (((x86Image).drop 190).take (width 190)) = [0x25,0x33,0x01,0x00,0x00] by decide +kernel]
  rfl

theorem dec195 : decode (((x86Image).drop 195).take (width 195)) =
    some ⟨.jmp (.rel 5), 2⟩ := by
  rw [show (((x86Image).drop 195).take (width 195)) = [0xeb,0x05] by decide +kernel]
  rfl

theorem dec197 : decode (((x86Image).drop 197).take (width 197)) =
    some ⟨.mov .d (.reg .rax) (.imm 306), 5⟩ := by
  rw [show (((x86Image).drop 197).take (width 197)) = [0xb8,0x32,0x01,0x00,0x00] by decide +kernel]
  rfl

theorem dec202 : decode (((x86Image).drop 202).take (width 202)) =
    some ⟨.bin .add .q (.reg .rsp) (.imm 120), 4⟩ := by
  rw [show (((x86Image).drop 202).take (width 202)) = [0x48,0x83,0xc4,0x78] by decide +kernel]
  rfl

theorem dec206 : decode (((x86Image).drop 206).take (width 206)) =
    some ⟨.pop .q (.reg .r15), 2⟩ := by
  rw [show (((x86Image).drop 206).take (width 206)) = [0x41,0x5f] by decide +kernel]
  rfl

theorem dec208 : decode (((x86Image).drop 208).take (width 208)) =
    some ⟨.pop .q (.reg .r14), 2⟩ := by
  rw [show (((x86Image).drop 208).take (width 208)) = [0x41,0x5e] by decide +kernel]
  rfl

theorem dec210 : decode (((x86Image).drop 210).take (width 210)) =
    some ⟨.pop .q (.reg .r13), 2⟩ := by
  rw [show (((x86Image).drop 210).take (width 210)) = [0x41,0x5d] by decide +kernel]
  rfl

theorem dec212 : decode (((x86Image).drop 212).take (width 212)) =
    some ⟨.pop .q (.reg .r12), 2⟩ := by
  rw [show (((x86Image).drop 212).take (width 212)) = [0x41,0x5c] by decide +kernel]
  rfl

theorem dec214 : decode (((x86Image).drop 214).take (width 214)) =
    some ⟨.pop .q (.reg .rbp), 1⟩ := by
  rw [show (((x86Image).drop 214).take (width 214)) = [0x5d] by decide +kernel]
  rfl

theorem dec215 : decode (((x86Image).drop 215).take (width 215)) =
    some ⟨.pop .q (.reg .rbx), 1⟩ := by
  rw [show (((x86Image).drop 215).take (width 215)) = [0x5b] by decide +kernel]
  rfl

theorem dec216 : decode (((x86Image).drop 216).take (width 216)) =
    some ⟨.ret, 1⟩ := by
  rw [show (((x86Image).drop 216).take (width 216)) = [0xc3] by decide +kernel]
  rfl

end Quic.OnFin.X86_64
