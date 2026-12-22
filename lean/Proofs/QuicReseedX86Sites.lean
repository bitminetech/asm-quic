import Proofs.QuicReseedX86Frame
namespace Quic.Reseed.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Reseed.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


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

theorem dec10 (win : Bool) : decode (((text win).drop 10).take (width 10)) = some ⟨.bin .sub .q (.reg .rsp) (.imm 136), 7⟩ := by
  rw [show (((text win).drop 10).take (width 10)) = [0x48,0x81,0xec,0x88,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec17 (win : Bool) : decode (((text win).drop 17).take (width 17)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 88), 9⟩ := by
  rw [show (((text win).drop 17).take (width 17)) = [0x48,0xc7,0x44,0x24,0x20,0x58,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec26 (win : Bool) : decode (((text win).drop 26).take (width 26)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 24), 9⟩ := by
  rw [show (((text win).drop 26).take (width 26)) = [0x48,0xc7,0x44,0x24,0x28,0x18,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec35 (win : Bool) : decode (((text win).drop 35).take (width 35)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 64), 9⟩ := by
  rw [show (((text win).drop 35).take (width 35)) = [0x48,0xc7,0x44,0x24,0x30,0x40,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec44 (win : Bool) : decode (((text win).drop 44).take (width 44)) = some ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 224}), 7⟩ := by
  rw [show (((text win).drop 44).take (width 44)) = [0x49,0x8b,0x87,0xe0,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec51 (win : Bool) : decode (((text win).drop 51).take (width 51)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rax), 5⟩ := by
  rw [show (((text win).drop 51).take (width 51)) = [0x48,0x89,0x44,0x24,0x38] by cases win <;> decide +kernel]
  rfl

theorem dec56 (win : Bool) : decode (((text win).drop 56).take (width 56)) = some ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 232}), 7⟩ := by
  rw [show (((text win).drop 56).take (width 56)) = [0x49,0x8b,0x87,0xe8,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec63 (win : Bool) : decode (((text win).drop 63).take (width 63)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rax), 5⟩ := by
  rw [show (((text win).drop 63).take (width 63)) = [0x48,0x89,0x44,0x24,0x40] by cases win <;> decide +kernel]
  rfl

theorem dec68 (win : Bool) : decode (((text win).drop 68).take (width 68)) = some ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 240}), 7⟩ := by
  rw [show (((text win).drop 68).take (width 68)) = [0x49,0x8b,0x87,0xf0,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec75 (win : Bool) : decode (((text win).drop 75).take (width 75)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rax), 5⟩ := by
  rw [show (((text win).drop 75).take (width 75)) = [0x48,0x89,0x44,0x24,0x48] by cases win <;> decide +kernel]
  rfl

theorem dec80 (win : Bool) : decode (((text win).drop 80).take (width 80)) = some ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 248}), 7⟩ := by
  rw [show (((text win).drop 80).take (width 80)) = [0x49,0x8b,0x87,0xf8,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec87 (win : Bool) : decode (((text win).drop 87).take (width 87)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rax), 5⟩ := by
  rw [show (((text win).drop 87).take (width 87)) = [0x48,0x89,0x44,0x24,0x50] by cases win <;> decide +kernel]
  rfl

theorem dec92 (win : Bool) : decode (((text win).drop 92).take (width 92)) = some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 0}), 3⟩ := by
  rw [show (((text win).drop 92).take (width 92)) = [0x48,0x8b,0x07] by cases win <;> decide +kernel]
  rfl

theorem dec95 (win : Bool) : decode (((text win).drop 95).take (width 95)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .rax), 5⟩ := by
  rw [show (((text win).drop 95).take (width 95)) = [0x48,0x89,0x44,0x24,0x58] by cases win <;> decide +kernel]
  rfl

theorem dec100 (win : Bool) : decode (((text win).drop 100).take (width 100)) = some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 8}), 4⟩ := by
  rw [show (((text win).drop 100).take (width 100)) = [0x48,0x8b,0x47,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec104 (win : Bool) : decode (((text win).drop 104).take (width 104)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .rax), 5⟩ := by
  rw [show (((text win).drop 104).take (width 104)) = [0x48,0x89,0x44,0x24,0x60] by cases win <;> decide +kernel]
  rfl

theorem dec109 (win : Bool) : decode (((text win).drop 109).take (width 109)) = some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 16}), 4⟩ := by
  rw [show (((text win).drop 109).take (width 109)) = [0x48,0x8b,0x47,0x10] by cases win <;> decide +kernel]
  rfl

theorem dec113 (win : Bool) : decode (((text win).drop 113).take (width 113)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .rax), 5⟩ := by
  rw [show (((text win).drop 113).take (width 113)) = [0x48,0x89,0x44,0x24,0x68] by cases win <;> decide +kernel]
  rfl

theorem dec118 (win : Bool) : decode (((text win).drop 118).take (width 118)) = some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 24}), 4⟩ := by
  rw [show (((text win).drop 118).take (width 118)) = [0x48,0x8b,0x47,0x18] by cases win <;> decide +kernel]
  rfl

theorem dec122 (win : Bool) : decode (((text win).drop 122).take (width 122)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.reg .rax), 5⟩ := by
  rw [show (((text win).drop 122).take (width 122)) = [0x48,0x89,0x44,0x24,0x70] by cases win <;> decide +kernel]
  rfl

theorem dec127 (win : Bool) : decode (((text win).drop 127).take (width 127)) = some ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩ := by
  rw [show (((text win).drop 127).take (width 127)) = [0x48,0x8d,0x7c,0x24,0x20] by cases win <;> decide +kernel]
  rfl

theorem dec132 (win : Bool) : decode (((text win).drop 132).take (width 132)) = some ⟨.lea .q .rsi {base := some .r15, disp := 224}, 7⟩ := by
  rw [show (((text win).drop 132).take (width 132)) = [0x49,0x8d,0xb7,0xe0,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec139 (win : Bool) : decode (((text win).drop 139).take (width 139)) = some ⟨.call (.rel (disp win)), 5⟩ := by
  cases win
  · rw [show (((text false).drop 139).take (width 139)) = [0xe8,0xc0,0x27,0x01,0x00] by decide +kernel];rfl
  · rw [show (((text true).drop 139).take (width 139)) = [0xe8,0xa0,0x5b,0xff,0xff] by decide +kernel];rfl

theorem dec144 (win : Bool) : decode (((text win).drop 144).take (width 144)) = some ⟨.bin .add .q (.reg .rsp) (.imm 136), 7⟩ := by
  rw [show (((text win).drop 144).take (width 144)) = [0x48,0x81,0xc4,0x88,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec151 (win : Bool) : decode (((text win).drop 151).take (width 151)) = some ⟨.pop .q (.reg .r15), 2⟩ := by
  rw [show (((text win).drop 151).take (width 151)) = [0x41,0x5f] by cases win <;> decide +kernel]
  rfl

theorem dec153 (win : Bool) : decode (((text win).drop 153).take (width 153)) = some ⟨.pop .q (.reg .r14), 2⟩ := by
  rw [show (((text win).drop 153).take (width 153)) = [0x41,0x5e] by cases win <;> decide +kernel]
  rfl

theorem dec155 (win : Bool) : decode (((text win).drop 155).take (width 155)) = some ⟨.pop .q (.reg .r13), 2⟩ := by
  rw [show (((text win).drop 155).take (width 155)) = [0x41,0x5d] by cases win <;> decide +kernel]
  rfl

theorem dec157 (win : Bool) : decode (((text win).drop 157).take (width 157)) = some ⟨.pop .q (.reg .r12), 2⟩ := by
  rw [show (((text win).drop 157).take (width 157)) = [0x41,0x5c] by cases win <;> decide +kernel]
  rfl

theorem dec159 (win : Bool) : decode (((text win).drop 159).take (width 159)) = some ⟨.pop .q (.reg .rbp), 1⟩ := by
  rw [show (((text win).drop 159).take (width 159)) = [0x5d] by cases win <;> decide +kernel]
  rfl

theorem dec160 (win : Bool) : decode (((text win).drop 160).take (width 160)) = some ⟨.pop .q (.reg .rbx), 1⟩ := by
  rw [show (((text win).drop 160).take (width 160)) = [0x5b] by cases win <;> decide +kernel]
  rfl

theorem dec161 (win : Bool) : decode (((text win).drop 161).take (width 161)) = some ⟨.ret, 1⟩ := by
  rw [show (((text win).drop 161).take (width 161)) = [0xc3] by cases win <;> decide +kernel]
  rfl

end Quic.Reseed.X86_64
