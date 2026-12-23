import Expected.QuicHpCoreX86Program

namespace Quic.HpCore.X86_64
open X86 Quic.HpCore.Registered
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
    some ⟨.bin .sub .q (.reg .rsp) (.imm 136), 7⟩ := by
  rw [show (((x86Image win).drop 10).take (width 10)) = [0x48,0x81,0xec,0x88,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec17 (win : Bool) : decode (((x86Image win).drop 17).take (width 17)) =
    some ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩ := by
  rw [show (((x86Image win).drop 17).take (width 17)) = [0x48,0x89,0xd5] by cases win <;> decide +kernel]
  rfl

theorem dec20 (win : Bool) : decode (((x86Image win).drop 20).take (width 20)) =
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ := by
  rw [show (((x86Image win).drop 20).take (width 20)) = [0x48,0x8b,0x06] by cases win <;> decide +kernel]
  rfl

theorem dec23 (win : Bool) : decode (((x86Image win).drop 23).take (width 23)) =
    some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 8}), 4⟩ := by
  rw [show (((x86Image win).drop 23).take (width 23)) = [0x48,0x8b,0x4e,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec27 (win : Bool) : decode (((x86Image win).drop 27).take (width 27)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.reg .rax), 5⟩ := by
  rw [show (((x86Image win).drop 27).take (width 27)) = [0x48,0x89,0x44,0x24,0x70] by cases win <;> decide +kernel]
  rfl

theorem dec32 (win : Bool) : decode (((x86Image win).drop 32).take (width 32)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 120}) (.reg .rcx), 5⟩ := by
  rw [show (((x86Image win).drop 32).take (width 32)) = [0x48,0x89,0x4c,0x24,0x78] by cases win <;> decide +kernel]
  rfl

theorem dec37 (win : Bool) : decode (((x86Image win).drop 37).take (width 37)) =
    some ⟨.mov .d (.reg .rax) (.imm 16), 5⟩ := by
  rw [show (((x86Image win).drop 37).take (width 37)) = [0xb8,0x10,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec42 (win : Bool) : decode (((x86Image win).drop 42).take (width 42)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax), 5⟩ := by
  rw [show (((x86Image win).drop 42).take (width 42)) = [0x48,0x89,0x44,0x24,0x30] by cases win <;> decide +kernel]
  rfl

theorem dec47 (win : Bool) : decode (((x86Image win).drop 47).take (width 47)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 40), 9⟩ := by
  rw [show (((x86Image win).drop 47).take (width 47)) = [0x48,0xc7,0x44,0x24,0x20,0x28,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec56 (win : Bool) : decode (((x86Image win).drop 56).take (width 56)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 24), 9⟩ := by
  rw [show (((x86Image win).drop 56).take (width 56)) = [0x48,0xc7,0x44,0x24,0x28,0x18,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec65 (win : Bool) : decode (((x86Image win).drop 65).take (width 65)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.imm 0), 9⟩ := by
  rw [show (((x86Image win).drop 65).take (width 65)) = [0x48,0xc7,0x44,0x24,0x38,0x00,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec74 (win : Bool) : decode (((x86Image win).drop 74).take (width 74)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.imm 0), 9⟩ := by
  rw [show (((x86Image win).drop 74).take (width 74)) = [0x48,0xc7,0x44,0x24,0x40,0x00,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec83 (win : Bool) : decode (((x86Image win).drop 83).take (width 83)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.imm 40), 9⟩ := by
  rw [show (((x86Image win).drop 83).take (width 83)) = [0x48,0xc7,0x44,0x24,0x48,0x28,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec92 (win : Bool) : decode (((x86Image win).drop 92).take (width 92)) =
    some ⟨.lea .q .rsi {base := some .rsp, disp := 112}, 5⟩ := by
  rw [show (((x86Image win).drop 92).take (width 92)) = [0x48,0x8d,0x74,0x24,0x70] by cases win <;> decide +kernel]
  rfl

theorem dec97 (win : Bool) : decode (((x86Image win).drop 97).take (width 97)) =
    some ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ := by
  rw [show (((x86Image win).drop 97).take (width 97)) = [0x48,0x8d,0x54,0x24,0x20] by cases win <;> decide +kernel]
  rfl

theorem dec102 (win : Bool) : decode (((x86Image win).drop 102).take (width 102)) =
    some ⟨.lea .q .rcx {base := some .rsp, disp := 72}, 5⟩ := by
  rw [show (((x86Image win).drop 102).take (width 102)) = [0x48,0x8d,0x4c,0x24,0x48] by cases win <;> decide +kernel]
  rfl

theorem dec107 (win : Bool) : decode (((x86Image win).drop 107).take (width 107)) =
    some (if win then ⟨.call (.rel (-42400)), 5⟩ else ⟨.call (.rel 75392), 5⟩) := by
  cases win <;> rfl

theorem dec112 (win : Bool) : decode (((x86Image win).drop 112).take (width 112)) =
    some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ := by
  rw [show (((x86Image win).drop 112).take (width 112)) = [0x48,0x85,0xc0] by cases win <;> decide +kernel]
  rfl

theorem dec115 (win : Bool) : decode (((x86Image win).drop 115).take (width 115)) =
    some ⟨.jcc .ne 18, 2⟩ := by
  rw [show (((x86Image win).drop 115).take (width 115)) = [0x75,0x12] by cases win <;> decide +kernel]
  rfl

theorem dec117 (win : Bool) : decode (((x86Image win).drop 117).take (width 117)) =
    some ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 96}), 5⟩ := by
  rw [show (((x86Image win).drop 117).take (width 117)) = [0x4c,0x8b,0x44,0x24,0x60] by cases win <;> decide +kernel]
  rfl

theorem dec122 (win : Bool) : decode (((x86Image win).drop 122).take (width 122)) =
    some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 104}), 5⟩ := by
  rw [show (((x86Image win).drop 122).take (width 122)) = [0x48,0x8b,0x4c,0x24,0x68] by cases win <;> decide +kernel]
  rfl

theorem dec127 (win : Bool) : decode (((x86Image win).drop 127).take (width 127)) =
    some ⟨.mov .q (.mem {base := some .rbp}) (.reg .r8), 4⟩ := by
  rw [show (((x86Image win).drop 127).take (width 127)) = [0x4c,0x89,0x45,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec131 (win : Bool) : decode (((x86Image win).drop 131).take (width 131)) =
    some ⟨.mov .q (.mem {base := some .rbp, disp := 8}) (.reg .rcx), 4⟩ := by
  rw [show (((x86Image win).drop 131).take (width 131)) = [0x48,0x89,0x4d,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec135 (win : Bool) : decode (((x86Image win).drop 135).take (width 135)) =
    some ⟨.bin .add .q (.reg .rsp) (.imm 136), 7⟩ := by
  rw [show (((x86Image win).drop 135).take (width 135)) = [0x48,0x81,0xc4,0x88,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec142 (win : Bool) : decode (((x86Image win).drop 142).take (width 142)) =
    some ⟨.pop .q (.reg .r15), 2⟩ := by
  rw [show (((x86Image win).drop 142).take (width 142)) = [0x41,0x5f] by cases win <;> decide +kernel]
  rfl

theorem dec144 (win : Bool) : decode (((x86Image win).drop 144).take (width 144)) =
    some ⟨.pop .q (.reg .r14), 2⟩ := by
  rw [show (((x86Image win).drop 144).take (width 144)) = [0x41,0x5e] by cases win <;> decide +kernel]
  rfl

theorem dec146 (win : Bool) : decode (((x86Image win).drop 146).take (width 146)) =
    some ⟨.pop .q (.reg .r13), 2⟩ := by
  rw [show (((x86Image win).drop 146).take (width 146)) = [0x41,0x5d] by cases win <;> decide +kernel]
  rfl

theorem dec148 (win : Bool) : decode (((x86Image win).drop 148).take (width 148)) =
    some ⟨.pop .q (.reg .r12), 2⟩ := by
  rw [show (((x86Image win).drop 148).take (width 148)) = [0x41,0x5c] by cases win <;> decide +kernel]
  rfl

theorem dec150 (win : Bool) : decode (((x86Image win).drop 150).take (width 150)) =
    some ⟨.pop .q (.reg .rbp), 1⟩ := by
  rw [show (((x86Image win).drop 150).take (width 150)) = [0x5d] by cases win <;> decide +kernel]
  rfl

theorem dec151 (win : Bool) : decode (((x86Image win).drop 151).take (width 151)) =
    some ⟨.pop .q (.reg .rbx), 1⟩ := by
  rw [show (((x86Image win).drop 151).take (width 151)) = [0x5b] by cases win <;> decide +kernel]
  rfl

theorem dec152 (win : Bool) : decode (((x86Image win).drop 152).take (width 152)) =
    some ⟨.ret, 1⟩ := by
  rw [show (((x86Image win).drop 152).take (width 152)) = [0xc3] by cases win <;> decide +kernel]
  rfl

end Quic.HpCore.X86_64
