import Proofs.QuicRandomX86Frame
namespace Quic.Random.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Random.Registered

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

theorem dec10 (win : Bool) : decode (((text win).drop 10).take (width 10)) = some ⟨.bin .sub .q (.reg .rsp) (.imm 152), 7⟩ := by
  rw [show (((text win).drop 10).take (width 10)) = [0x48,0x81,0xec,0x98,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec17 (win : Bool) : decode (((text win).drop 17).take (width 17)) = some ⟨.mov .q (.reg .rbp) (.reg .rdi), 3⟩ := by
  rw [show (((text win).drop 17).take (width 17)) = [0x48,0x89,0xfd] by cases win <;> decide +kernel]
  rfl

theorem dec20 (win : Bool) : decode (((text win).drop 20).take (width 20)) = some ⟨.mov .q (.reg .r12) (.reg .rsi), 3⟩ := by
  rw [show (((text win).drop 20).take (width 20)) = [0x49,0x89,0xf4] by cases win <;> decide +kernel]
  rfl

theorem dec23 (win : Bool) : decode (((text win).drop 23).take (width 23)) = some ⟨.bin .test .q (.reg .r12) (.reg .r12), 3⟩ := by
  rw [show (((text win).drop 23).take (width 23)) = [0x4d,0x85,0xe4] by cases win <;> decide +kernel]
  rfl

theorem dec26 (win : Bool) : decode (((text win).drop 26).take (width 26)) = some ⟨.jcc .e 213, 6⟩ := by
  rw [show (((text win).drop 26).take (width 26)) = [0x0f,0x84,0xd5,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec32 (win : Bool) : decode (((text win).drop 32).take (width 32)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 64), 9⟩ := by
  rw [show (((text win).drop 32).take (width 32)) = [0x48,0xc7,0x44,0x24,0x20,0x40,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec41 (win : Bool) : decode (((text win).drop 41).take (width 41)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 24), 9⟩ := by
  rw [show (((text win).drop 41).take (width 41)) = [0x48,0xc7,0x44,0x24,0x28,0x18,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec50 (win : Bool) : decode (((text win).drop 50).take (width 50)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 40), 9⟩ := by
  rw [show (((text win).drop 50).take (width 50)) = [0x48,0xc7,0x44,0x24,0x30,0x28,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec59 (win : Bool) : decode (((text win).drop 59).take (width 59)) = some ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 224}), 7⟩ := by
  rw [show (((text win).drop 59).take (width 59)) = [0x49,0x8b,0x87,0xe0,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec66 (win : Bool) : decode (((text win).drop 66).take (width 66)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rax), 5⟩ := by
  rw [show (((text win).drop 66).take (width 66)) = [0x48,0x89,0x44,0x24,0x38] by cases win <;> decide +kernel]
  rfl

theorem dec71 (win : Bool) : decode (((text win).drop 71).take (width 71)) = some ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 232}), 7⟩ := by
  rw [show (((text win).drop 71).take (width 71)) = [0x49,0x8b,0x87,0xe8,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec78 (win : Bool) : decode (((text win).drop 78).take (width 78)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rax), 5⟩ := by
  rw [show (((text win).drop 78).take (width 78)) = [0x48,0x89,0x44,0x24,0x40] by cases win <;> decide +kernel]
  rfl

theorem dec83 (win : Bool) : decode (((text win).drop 83).take (width 83)) = some ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 240}), 7⟩ := by
  rw [show (((text win).drop 83).take (width 83)) = [0x49,0x8b,0x87,0xf0,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec90 (win : Bool) : decode (((text win).drop 90).take (width 90)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rax), 5⟩ := by
  rw [show (((text win).drop 90).take (width 90)) = [0x48,0x89,0x44,0x24,0x48] by cases win <;> decide +kernel]
  rfl

theorem dec95 (win : Bool) : decode (((text win).drop 95).take (width 95)) = some ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 248}), 7⟩ := by
  rw [show (((text win).drop 95).take (width 95)) = [0x49,0x8b,0x87,0xf8,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec102 (win : Bool) : decode (((text win).drop 102).take (width 102)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rax), 5⟩ := by
  rw [show (((text win).drop 102).take (width 102)) = [0x48,0x89,0x44,0x24,0x50] by cases win <;> decide +kernel]
  rfl

theorem dec107 (win : Bool) : decode (((text win).drop 107).take (width 107)) = some ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 256}), 7⟩ := by
  rw [show (((text win).drop 107).take (width 107)) = [0x49,0x8b,0x87,0x00,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec114 (win : Bool) : decode (((text win).drop 114).take (width 114)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .rax), 5⟩ := by
  rw [show (((text win).drop 114).take (width 114)) = [0x48,0x89,0x44,0x24,0x58] by cases win <;> decide +kernel]
  rfl

theorem dec119 (win : Bool) : decode (((text win).drop 119).take (width 119)) = some ⟨.un .inc .q (.reg .rax), 3⟩ := by
  rw [show (((text win).drop 119).take (width 119)) = [0x48,0xff,0xc0] by cases win <;> decide +kernel]
  rfl

theorem dec122 (win : Bool) : decode (((text win).drop 122).take (width 122)) = some ⟨.mov .q (.mem {base := some .r15, disp := 256}) (.reg .rax), 7⟩ := by
  rw [show (((text win).drop 122).take (width 122)) = [0x49,0x89,0x87,0x00,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec129 (win : Bool) : decode (((text win).drop 129).take (width 129)) = some ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩ := by
  rw [show (((text win).drop 129).take (width 129)) = [0x48,0x8d,0x7c,0x24,0x20] by cases win <;> decide +kernel]
  rfl

theorem dec134 (win : Bool) : decode (((text win).drop 134).take (width 134)) = some ⟨.lea .q .rsi {base := some .rsp, disp := 96}, 5⟩ := by
  rw [show (((text win).drop 134).take (width 134)) = [0x48,0x8d,0x74,0x24,0x60] by cases win <;> decide +kernel]
  rfl

theorem dec139 (win : Bool) : decode (((text win).drop 139).take (width 139)) = some ⟨.call (.rel (disp win)), 5⟩ := by
  cases win
  · rw [show (((text false).drop 139).take (width 139)) = [0xe8,0xd0,0x28,0x01,0x00] by decide +kernel];rfl
  · rw [show (((text true).drop 139).take (width 139)) = [0xe8,0xb0,0x5c,0xff,0xff] by decide +kernel];rfl

theorem dec144 (win : Bool) : decode (((text win).drop 144).take (width 144)) = some ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩ := by
  rw [show (((text win).drop 144).take (width 144)) = [0xba,0x20,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec149 (win : Bool) : decode (((text win).drop 149).take (width 149)) = some ⟨.bin .cmp .q (.reg .r12) (.reg .rdx), 3⟩ := by
  rw [show (((text win).drop 149).take (width 149)) = [0x49,0x39,0xd4] by cases win <;> decide +kernel]
  rfl

theorem dec152 (win : Bool) : decode (((text win).drop 152).take (width 152)) = some ⟨.cmov .b .q .rdx (.reg .r12), 4⟩ := by
  rw [show (((text win).drop 152).take (width 152)) = [0x49,0x0f,0x42,0xd4] by cases win <;> decide +kernel]
  rfl

theorem dec156 (win : Bool) : decode (((text win).drop 156).take (width 156)) = some ⟨.bin .sub .q (.reg .r12) (.reg .rdx), 3⟩ := by
  rw [show (((text win).drop 156).take (width 156)) = [0x49,0x29,0xd4] by cases win <;> decide +kernel]
  rfl

theorem dec159 (win : Bool) : decode (((text win).drop 159).take (width 159)) = some ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ := by
  rw [show (((text win).drop 159).take (width 159)) = [0x48,0x89,0xef] by cases win <;> decide +kernel]
  rfl

theorem dec162 (win : Bool) : decode (((text win).drop 162).take (width 162)) = some ⟨.lea .q .rsi {base := some .rsp, disp := 96}, 5⟩ := by
  rw [show (((text win).drop 162).take (width 162)) = [0x48,0x8d,0x74,0x24,0x60] by cases win <;> decide +kernel]
  rfl

theorem dec167 (win : Bool) : decode (((text win).drop 167).take (width 167)) = some ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ := by
  rw [show (((text win).drop 167).take (width 167)) = [0x48,0x89,0xf9] by cases win <;> decide +kernel]
  rfl

theorem dec170 (win : Bool) : decode (((text win).drop 170).take (width 170)) = some ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ := by
  rw [show (((text win).drop 170).take (width 170)) = [0x48,0x09,0xf1] by cases win <;> decide +kernel]
  rfl

theorem dec173 (win : Bool) : decode (((text win).drop 173).take (width 173)) = some ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ := by
  rw [show (((text win).drop 173).take (width 173)) = [0xf6,0xc1,0x07] by cases win <;> decide +kernel]
  rfl

theorem dec176 (win : Bool) : decode (((text win).drop 176).take (width 176)) = some ⟨.jcc .ne 51, 2⟩ := by
  rw [show (((text win).drop 176).take (width 176)) = [0x75,0x33] by cases win <;> decide +kernel]
  rfl

theorem dec178 (win : Bool) : decode (((text win).drop 178).take (width 178)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 128}) (.reg .rdx), 8⟩ := by
  rw [show (((text win).drop 178).take (width 178)) = [0x48,0x89,0x94,0x24,0x80,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec186 (win : Bool) : decode (((text win).drop 186).take (width 186)) = some ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ := by
  rw [show (((text win).drop 186).take (width 186)) = [0x48,0x8d,0x0c,0x17] by cases win <;> decide +kernel]
  rfl

theorem dec190 (win : Bool) : decode (((text win).drop 190).take (width 190)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 136}) (.reg .rcx), 8⟩ := by
  rw [show (((text win).drop 190).take (width 190)) = [0x48,0x89,0x8c,0x24,0x88,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec198 (win : Bool) : decode (((text win).drop 198).take (width 198)) = some ⟨.lea .q .rdx {base := some .rsp, disp := 128}, 8⟩ := by
  rw [show (((text win).drop 198).take (width 198)) = [0x48,0x8d,0x94,0x24,0x80,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec206 (win : Bool) : decode (((text win).drop 206).take (width 206)) = some ⟨.call (.rel (-803)), 5⟩ := by
  rw [show (((text win).drop 206).take (width 206)) = [0xe8,0xdd,0xfc,0xff,0xff] by cases win <;> decide +kernel]
  rfl

theorem dec211 (win : Bool) : decode (((text win).drop 211).take (width 211)) = some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 128}), 8⟩ := by
  rw [show (((text win).drop 211).take (width 211)) = [0x48,0x8b,0x94,0x24,0x80,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec219 (win : Bool) : decode (((text win).drop 219).take (width 219)) = some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 136}), 8⟩ := by
  rw [show (((text win).drop 219).take (width 219)) = [0x48,0x8b,0x84,0x24,0x88,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec227 (win : Bool) : decode (((text win).drop 227).take (width 227)) = some ⟨.jmp (.rel 8), 2⟩ := by
  rw [show (((text win).drop 227).take (width 227)) = [0xeb,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec229 (win : Bool) : decode (((text win).drop 229).take (width 229)) = some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ := by
  rw [show (((text win).drop 229).take (width 229)) = [0x48,0x89,0xd1] by cases win <;> decide +kernel]
  rfl

theorem dec232 (win : Bool) : decode (((text win).drop 232).take (width 232)) = some ⟨.repstrop .rep .movs .b, 2⟩ := by
  rw [show (((text win).drop 232).take (width 232)) = [0xf3,0xa4] by cases win <;> decide +kernel]
  rfl

theorem dec234 (win : Bool) : decode (((text win).drop 234).take (width 234)) = some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ := by
  rw [show (((text win).drop 234).take (width 234)) = [0x48,0x89,0xf8] by cases win <;> decide +kernel]
  rfl

theorem dec237 (win : Bool) : decode (((text win).drop 237).take (width 237)) = some ⟨.mov .q (.reg .rbp) (.reg .rax), 3⟩ := by
  rw [show (((text win).drop 237).take (width 237)) = [0x48,0x89,0xc5] by cases win <;> decide +kernel]
  rfl

theorem dec240 (win : Bool) : decode (((text win).drop 240).take (width 240)) = some ⟨.jmp (.rel (-222)), 5⟩ := by
  rw [show (((text win).drop 240).take (width 240)) = [0xe9,0x22,0xff,0xff,0xff] by cases win <;> decide +kernel]
  rfl

theorem dec245 (win : Bool) : decode (((text win).drop 245).take (width 245)) = some ⟨.bin .add .q (.reg .rsp) (.imm 152), 7⟩ := by
  rw [show (((text win).drop 245).take (width 245)) = [0x48,0x81,0xc4,0x98,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec252 (win : Bool) : decode (((text win).drop 252).take (width 252)) = some ⟨.pop .q (.reg .r15), 2⟩ := by
  rw [show (((text win).drop 252).take (width 252)) = [0x41,0x5f] by cases win <;> decide +kernel]
  rfl

theorem dec254 (win : Bool) : decode (((text win).drop 254).take (width 254)) = some ⟨.pop .q (.reg .r14), 2⟩ := by
  rw [show (((text win).drop 254).take (width 254)) = [0x41,0x5e] by cases win <;> decide +kernel]
  rfl

theorem dec256 (win : Bool) : decode (((text win).drop 256).take (width 256)) = some ⟨.pop .q (.reg .r13), 2⟩ := by
  rw [show (((text win).drop 256).take (width 256)) = [0x41,0x5d] by cases win <;> decide +kernel]
  rfl

theorem dec258 (win : Bool) : decode (((text win).drop 258).take (width 258)) = some ⟨.pop .q (.reg .r12), 2⟩ := by
  rw [show (((text win).drop 258).take (width 258)) = [0x41,0x5c] by cases win <;> decide +kernel]
  rfl

theorem dec260 (win : Bool) : decode (((text win).drop 260).take (width 260)) = some ⟨.pop .q (.reg .rbp), 1⟩ := by
  rw [show (((text win).drop 260).take (width 260)) = [0x5d] by cases win <;> decide +kernel]
  rfl

theorem dec261 (win : Bool) : decode (((text win).drop 261).take (width 261)) = some ⟨.pop .q (.reg .rbx), 1⟩ := by
  rw [show (((text win).drop 261).take (width 261)) = [0x5b] by cases win <;> decide +kernel]
  rfl

theorem dec262 (win : Bool) : decode (((text win).drop 262).take (width 262)) = some ⟨.ret, 1⟩ := by
  rw [show (((text win).drop 262).take (width 262)) = [0xc3] by cases win <;> decide +kernel]
  rfl

end Quic.Random.X86_64
