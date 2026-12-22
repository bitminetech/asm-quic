import Expected.QuicFinMessageX86Path

namespace Quic.FinMessage.X86_64
open X86 Quic.FinMessage.Registered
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
    some ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩ := by
  rw [show (((x86Image).drop 10).take (width 10)) = [0x48,0x83,0xec,0x28] by decide +kernel]
  rfl

theorem dec14 : decode (((x86Image).drop 14).take (width 14)) =
    some ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩ := by
  rw [show (((x86Image).drop 14).take (width 14)) = [0x49,0x89,0xfc] by decide +kernel]
  rfl

theorem dec17 : decode (((x86Image).drop 17).take (width 17)) =
    some ⟨.mov .b (.mem {base := some .r12}) (.imm 20), 5⟩ := by
  rw [show (((x86Image).drop 17).take (width 17)) = [0x41,0xc6,0x04,0x24,0x14] by decide +kernel]
  rfl

theorem dec22 : decode (((x86Image).drop 22).take (width 22)) =
    some ⟨.mov .b (.mem {base := some .r12, disp := 1}) (.imm 0), 6⟩ := by
  rw [show (((x86Image).drop 22).take (width 22)) = [0x41,0xc6,0x44,0x24,0x01,0x00] by decide +kernel]
  rfl

theorem dec28 : decode (((x86Image).drop 28).take (width 28)) =
    some ⟨.mov .b (.mem {base := some .r12, disp := 2}) (.imm 0), 6⟩ := by
  rw [show (((x86Image).drop 28).take (width 28)) = [0x41,0xc6,0x44,0x24,0x02,0x00] by decide +kernel]
  rfl

theorem dec34 : decode (((x86Image).drop 34).take (width 34)) =
    some ⟨.mov .b (.mem {base := some .r12, disp := 3}) (.imm 32), 6⟩ := by
  rw [show (((x86Image).drop 34).take (width 34)) = [0x41,0xc6,0x44,0x24,0x03,0x20] by decide +kernel]
  rfl

theorem dec40 : decode (((x86Image).drop 40).take (width 40)) =
    some ⟨.mov .q (.reg .rdi) (.reg .rsi), 3⟩ := by
  rw [show (((x86Image).drop 40).take (width 40)) = [0x48,0x89,0xf7] by decide +kernel]
  rfl

theorem dec43 : decode (((x86Image).drop 43).take (width 43)) =
    some ⟨.lea .q .rsi {base := some .r12, disp := 4}, 5⟩ := by
  rw [show (((x86Image).drop 43).take (width 43)) = [0x49,0x8d,0x74,0x24,0x04] by decide +kernel]
  rfl

theorem dec48 : decode (((x86Image).drop 48).take (width 48)) =
    some ⟨.call (.rel (-2885)), 5⟩ := by
  rw [show (((x86Image).drop 48).take (width 48)) = [0xe8,0xbb,0xf4,0xff,0xff] by decide +kernel]
  rfl

theorem dec53 : decode (((x86Image).drop 53).take (width 53)) =
    some ⟨.lea .q .rax {base := some .r12, disp := 36}, 5⟩ := by
  rw [show (((x86Image).drop 53).take (width 53)) = [0x49,0x8d,0x44,0x24,0x24] by decide +kernel]
  rfl

theorem dec58 : decode (((x86Image).drop 58).take (width 58)) =
    some ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ := by
  rw [show (((x86Image).drop 58).take (width 58)) = [0x48,0x83,0xc4,0x28] by decide +kernel]
  rfl

theorem dec62 : decode (((x86Image).drop 62).take (width 62)) =
    some ⟨.pop .q (.reg .r15), 2⟩ := by
  rw [show (((x86Image).drop 62).take (width 62)) = [0x41,0x5f] by decide +kernel]
  rfl

theorem dec64 : decode (((x86Image).drop 64).take (width 64)) =
    some ⟨.pop .q (.reg .r14), 2⟩ := by
  rw [show (((x86Image).drop 64).take (width 64)) = [0x41,0x5e] by decide +kernel]
  rfl

theorem dec66 : decode (((x86Image).drop 66).take (width 66)) =
    some ⟨.pop .q (.reg .r13), 2⟩ := by
  rw [show (((x86Image).drop 66).take (width 66)) = [0x41,0x5d] by decide +kernel]
  rfl

theorem dec68 : decode (((x86Image).drop 68).take (width 68)) =
    some ⟨.pop .q (.reg .r12), 2⟩ := by
  rw [show (((x86Image).drop 68).take (width 68)) = [0x41,0x5c] by decide +kernel]
  rfl

theorem dec70 : decode (((x86Image).drop 70).take (width 70)) =
    some ⟨.pop .q (.reg .rbp), 1⟩ := by
  rw [show (((x86Image).drop 70).take (width 70)) = [0x5d] by decide +kernel]
  rfl

theorem dec71 : decode (((x86Image).drop 71).take (width 71)) =
    some ⟨.pop .q (.reg .rbx), 1⟩ := by
  rw [show (((x86Image).drop 71).take (width 71)) = [0x5b] by decide +kernel]
  rfl

theorem dec72 : decode (((x86Image).drop 72).take (width 72)) =
    some ⟨.ret, 1⟩ := by
  rw [show (((x86Image).drop 72).take (width 72)) = [0xc3] by decide +kernel]
  rfl

end Quic.FinMessage.X86_64
