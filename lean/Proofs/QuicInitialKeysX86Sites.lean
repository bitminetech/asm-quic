import Expected.QuicInitialKeysX86Program

namespace Quic.InitialKeys.X86_64
open X86 Quic.InitialKeys.Registered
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
    some ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩ := by
  rw [show (((x86Image win).drop 10).take (width 10)) = [0x48,0x83,0xec,0x28] by cases win <;> decide +kernel]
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
    some ⟨.mov .q (.reg .r12) (.mem {base := some .rbx}), 3⟩ := by
  rw [show (((x86Image win).drop 20).take (width 20)) = [0x4c,0x8b,0x23] by cases win <;> decide +kernel]
  rfl

theorem dec23 (win : Bool) : decode (((x86Image win).drop 23).take (width 23)) =
    some ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ := by
  rw [show (((x86Image win).drop 23).take (width 23)) = [0xb8,0x02,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec28 (win : Bool) : decode (((x86Image win).drop 28).take (width 28)) =
    some ⟨.bin .cmp .q (.reg .r12) (.imm 20), 4⟩ := by
  rw [show (((x86Image win).drop 28).take (width 28)) = [0x49,0x83,0xfc,0x14] by cases win <;> decide +kernel]
  rfl

theorem dec32 (win : Bool) : decode (((x86Image win).drop 32).take (width 32)) =
    some ⟨.jcc .a 16, 2⟩ := by
  rw [show (((x86Image win).drop 32).take (width 32)) = [0x77,0x10] by cases win <;> decide +kernel]
  rfl

theorem dec34 (win : Bool) : decode (((x86Image win).drop 34).take (width 34)) =
    some ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ := by
  rw [show (((x86Image win).drop 34).take (width 34)) = [0x48,0x89,0xef] by cases win <;> decide +kernel]
  rfl

theorem dec37 (win : Bool) : decode (((x86Image win).drop 37).take (width 37)) =
    some ⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩ := by
  rw [show (((x86Image win).drop 37).take (width 37)) = [0x48,0x89,0xde] by cases win <;> decide +kernel]
  rfl

theorem dec40 (win : Bool) : decode (((x86Image win).drop 40).take (width 40)) =
    some ⟨.call (.rel 35), 5⟩ := by
  rw [show (((x86Image win).drop 40).take (width 40)) = [0xe8,0x23,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec45 (win : Bool) : decode (((x86Image win).drop 45).take (width 45)) =
    some ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ := by
  rw [show (((x86Image win).drop 45).take (width 45)) = [0xb8,0x00,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec50 (win : Bool) : decode (((x86Image win).drop 50).take (width 50)) =
    some ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ := by
  rw [show (((x86Image win).drop 50).take (width 50)) = [0x48,0x83,0xc4,0x28] by cases win <;> decide +kernel]
  rfl

theorem dec54 (win : Bool) : decode (((x86Image win).drop 54).take (width 54)) =
    some ⟨.pop .q (.reg .r15), 2⟩ := by
  rw [show (((x86Image win).drop 54).take (width 54)) = [0x41,0x5f] by cases win <;> decide +kernel]
  rfl

theorem dec56 (win : Bool) : decode (((x86Image win).drop 56).take (width 56)) =
    some ⟨.pop .q (.reg .r14), 2⟩ := by
  rw [show (((x86Image win).drop 56).take (width 56)) = [0x41,0x5e] by cases win <;> decide +kernel]
  rfl

theorem dec58 (win : Bool) : decode (((x86Image win).drop 58).take (width 58)) =
    some ⟨.pop .q (.reg .r13), 2⟩ := by
  rw [show (((x86Image win).drop 58).take (width 58)) = [0x41,0x5d] by cases win <;> decide +kernel]
  rfl

theorem dec60 (win : Bool) : decode (((x86Image win).drop 60).take (width 60)) =
    some ⟨.pop .q (.reg .r12), 2⟩ := by
  rw [show (((x86Image win).drop 60).take (width 60)) = [0x41,0x5c] by cases win <;> decide +kernel]
  rfl

theorem dec62 (win : Bool) : decode (((x86Image win).drop 62).take (width 62)) =
    some ⟨.pop .q (.reg .rbp), 1⟩ := by
  rw [show (((x86Image win).drop 62).take (width 62)) = [0x5d] by cases win <;> decide +kernel]
  rfl

theorem dec63 (win : Bool) : decode (((x86Image win).drop 63).take (width 63)) =
    some ⟨.pop .q (.reg .rbx), 1⟩ := by
  rw [show (((x86Image win).drop 63).take (width 63)) = [0x5b] by cases win <;> decide +kernel]
  rfl

theorem dec64 (win : Bool) : decode (((x86Image win).drop 64).take (width 64)) =
    some ⟨.ret, 1⟩ := by
  rw [show (((x86Image win).drop 64).take (width 64)) = [0xc3] by cases win <;> decide +kernel]
  rfl

end Quic.InitialKeys.X86_64
