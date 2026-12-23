import Expected.QuicInitialInstallX86Program

namespace Quic.InitialInstall.X86_64
open X86 Quic.InitialInstall.Registered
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
    some ⟨.bin .sub .q (.reg .rsp) (.imm 152), 7⟩ := by
  rw [show (((x86Image win).drop 10).take (width 10)) = [0x48,0x81,0xec,0x98,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec17 (win : Bool) : decode (((x86Image win).drop 17).take (width 17)) =
    some ⟨.mov .q (.reg .rsi) (.reg .rdi), 3⟩ := by
  rw [show (((x86Image win).drop 17).take (width 17)) = [0x48,0x89,0xfe] by cases win <;> decide +kernel]
  rfl

theorem dec20 (win : Bool) : decode (((x86Image win).drop 20).take (width 20)) =
    some ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩ := by
  rw [show (((x86Image win).drop 20).take (width 20)) = [0x48,0x8d,0x7c,0x24,0x20] by cases win <;> decide +kernel]
  rfl

theorem dec25 (win : Bool) : decode (((x86Image win).drop 25).take (width 25)) =
    some ⟨.call (.rel (-49454)), 5⟩ := by
  rw [show (((x86Image win).drop 25).take (width 25)) = [0xe8,0xd2,0x3e,0xff,0xff] by cases win <;> decide +kernel]
  rfl

theorem dec30 (win : Bool) : decode (((x86Image win).drop 30).take (width 30)) =
    some ⟨.lea .q .rbp {base := some .rbx, disp := 344}, 7⟩ := by
  rw [show (((x86Image win).drop 30).take (width 30)) = [0x48,0x8d,0xab,0x58,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec37 (win : Bool) : decode (((x86Image win).drop 37).take (width 37)) =
    some ⟨.lea .q .r12 {base := some .rsp, disp := 32}, 5⟩ := by
  rw [show (((x86Image win).drop 37).take (width 37)) = [0x4c,0x8d,0x64,0x24,0x20] by cases win <;> decide +kernel]
  rfl

theorem dec42 (win : Bool) : decode (((x86Image win).drop 42).take (width 42)) =
    some ⟨.lea .q .r13 {base := some .rsp, disp := 80}, 5⟩ := by
  rw [show (((x86Image win).drop 42).take (width 42)) = [0x4c,0x8d,0x6c,0x24,0x50] by cases win <;> decide +kernel]
  rfl

theorem dec47 (win : Bool) : decode (((x86Image win).drop 47).take (width 47)) =
    some ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩ := by
  rw [show (((x86Image win).drop 47).take (width 47)) = [0x4c,0x89,0xe6] by cases win <;> decide +kernel]
  rfl

theorem dec50 (win : Bool) : decode (((x86Image win).drop 50).take (width 50)) =
    some ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩ := by
  rw [show (((x86Image win).drop 50).take (width 50)) = [0x48,0x83,0x7b,0x10,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec55 (win : Bool) : decode (((x86Image win).drop 55).take (width 55)) =
    some ⟨.jcc .ne 3, 2⟩ := by
  rw [show (((x86Image win).drop 55).take (width 55)) = [0x75,0x03] by cases win <;> decide +kernel]
  rfl

theorem dec57 (win : Bool) : decode (((x86Image win).drop 57).take (width 57)) =
    some ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩ := by
  rw [show (((x86Image win).drop 57).take (width 57)) = [0x4c,0x89,0xee] by cases win <;> decide +kernel]
  rfl

theorem dec60 (win : Bool) : decode (((x86Image win).drop 60).take (width 60)) =
    some ⟨.lea .q .rdi {base := some .rbp, disp := 272}, 7⟩ := by
  rw [show (((x86Image win).drop 60).take (width 60)) = [0x48,0x8d,0xbd,0x10,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec67 (win : Bool) : decode (((x86Image win).drop 67).take (width 67)) =
    some ⟨.mov .d (.reg .rdx) (.imm 48), 5⟩ := by
  rw [show (((x86Image win).drop 67).take (width 67)) = [0xba,0x30,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec72 (win : Bool) : decode (((x86Image win).drop 72).take (width 72)) =
    some ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ := by
  rw [show (((x86Image win).drop 72).take (width 72)) = [0x48,0x89,0xf9] by cases win <;> decide +kernel]
  rfl

theorem dec75 (win : Bool) : decode (((x86Image win).drop 75).take (width 75)) =
    some ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ := by
  rw [show (((x86Image win).drop 75).take (width 75)) = [0x48,0x09,0xf1] by cases win <;> decide +kernel]
  rfl

theorem dec78 (win : Bool) : decode (((x86Image win).drop 78).take (width 78)) =
    some ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ := by
  rw [show (((x86Image win).drop 78).take (width 78)) = [0xf6,0xc1,0x07] by cases win <;> decide +kernel]
  rfl

theorem dec81 (win : Bool) : decode (((x86Image win).drop 81).take (width 81)) =
    some ⟨.jcc .ne 51, 2⟩ := by
  rw [show (((x86Image win).drop 81).take (width 81)) = [0x75,0x33] by cases win <;> decide +kernel]
  rfl

theorem dec83 (win : Bool) : decode (((x86Image win).drop 83).take (width 83)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 128}) (.reg .rdx), 8⟩ := by
  rw [show (((x86Image win).drop 83).take (width 83)) = [0x48,0x89,0x94,0x24,0x80,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec91 (win : Bool) : decode (((x86Image win).drop 91).take (width 91)) =
    some ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ := by
  rw [show (((x86Image win).drop 91).take (width 91)) = [0x48,0x8d,0x0c,0x17] by cases win <;> decide +kernel]
  rfl

theorem dec95 (win : Bool) : decode (((x86Image win).drop 95).take (width 95)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 136}) (.reg .rcx), 8⟩ := by
  rw [show (((x86Image win).drop 95).take (width 95)) = [0x48,0x89,0x8c,0x24,0x88,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec103 (win : Bool) : decode (((x86Image win).drop 103).take (width 103)) =
    some ⟨.lea .q .rdx {base := some .rsp, disp := 128}, 8⟩ := by
  rw [show (((x86Image win).drop 103).take (width 103)) = [0x48,0x8d,0x94,0x24,0x80,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec111 (win : Bool) : decode (((x86Image win).drop 111).take (width 111)) =
    some ⟨.call (.rel (-52548)), 5⟩ := by
  rw [show (((x86Image win).drop 111).take (width 111)) = [0xe8,0xbc,0x32,0xff,0xff] by cases win <;> decide +kernel]
  rfl

theorem dec116 (win : Bool) : decode (((x86Image win).drop 116).take (width 116)) =
    some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 128}), 8⟩ := by
  rw [show (((x86Image win).drop 116).take (width 116)) = [0x48,0x8b,0x94,0x24,0x80,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec124 (win : Bool) : decode (((x86Image win).drop 124).take (width 124)) =
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 136}), 8⟩ := by
  rw [show (((x86Image win).drop 124).take (width 124)) = [0x48,0x8b,0x84,0x24,0x88,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec132 (win : Bool) : decode (((x86Image win).drop 132).take (width 132)) =
    some ⟨.jmp (.rel 8), 2⟩ := by
  rw [show (((x86Image win).drop 132).take (width 132)) = [0xeb,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec134 (win : Bool) : decode (((x86Image win).drop 134).take (width 134)) =
    some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ := by
  rw [show (((x86Image win).drop 134).take (width 134)) = [0x48,0x89,0xd1] by cases win <;> decide +kernel]
  rfl

theorem dec137 (win : Bool) : decode (((x86Image win).drop 137).take (width 137)) =
    some ⟨.repstrop .rep .movs .b, 2⟩ := by
  rw [show (((x86Image win).drop 137).take (width 137)) = [0xf3,0xa4] by cases win <;> decide +kernel]
  rfl

theorem dec139 (win : Bool) : decode (((x86Image win).drop 139).take (width 139)) =
    some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ := by
  rw [show (((x86Image win).drop 139).take (width 139)) = [0x48,0x89,0xf8] by cases win <;> decide +kernel]
  rfl

theorem dec142 (win : Bool) : decode (((x86Image win).drop 142).take (width 142)) =
    some ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩ := by
  rw [show (((x86Image win).drop 142).take (width 142)) = [0x4c,0x89,0xee] by cases win <;> decide +kernel]
  rfl

theorem dec145 (win : Bool) : decode (((x86Image win).drop 145).take (width 145)) =
    some ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩ := by
  rw [show (((x86Image win).drop 145).take (width 145)) = [0x48,0x83,0x7b,0x10,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec150 (win : Bool) : decode (((x86Image win).drop 150).take (width 150)) =
    some ⟨.jcc .ne 3, 2⟩ := by
  rw [show (((x86Image win).drop 150).take (width 150)) = [0x75,0x03] by cases win <;> decide +kernel]
  rfl

theorem dec152 (win : Bool) : decode (((x86Image win).drop 152).take (width 152)) =
    some ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩ := by
  rw [show (((x86Image win).drop 152).take (width 152)) = [0x4c,0x89,0xe6] by cases win <;> decide +kernel]
  rfl

theorem dec155 (win : Bool) : decode (((x86Image win).drop 155).take (width 155)) =
    some ⟨.lea .q .rdi {base := some .rbp, disp := 320}, 7⟩ := by
  rw [show (((x86Image win).drop 155).take (width 155)) = [0x48,0x8d,0xbd,0x40,0x01,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec162 (win : Bool) : decode (((x86Image win).drop 162).take (width 162)) =
    some ⟨.mov .d (.reg .rdx) (.imm 48), 5⟩ := by
  rw [show (((x86Image win).drop 162).take (width 162)) = [0xba,0x30,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec167 (win : Bool) : decode (((x86Image win).drop 167).take (width 167)) =
    some ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ := by
  rw [show (((x86Image win).drop 167).take (width 167)) = [0x48,0x89,0xf9] by cases win <;> decide +kernel]
  rfl

theorem dec170 (win : Bool) : decode (((x86Image win).drop 170).take (width 170)) =
    some ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ := by
  rw [show (((x86Image win).drop 170).take (width 170)) = [0x48,0x09,0xf1] by cases win <;> decide +kernel]
  rfl

theorem dec173 (win : Bool) : decode (((x86Image win).drop 173).take (width 173)) =
    some ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ := by
  rw [show (((x86Image win).drop 173).take (width 173)) = [0xf6,0xc1,0x07] by cases win <;> decide +kernel]
  rfl

theorem dec176 (win : Bool) : decode (((x86Image win).drop 176).take (width 176)) =
    some ⟨.jcc .ne 51, 2⟩ := by
  rw [show (((x86Image win).drop 176).take (width 176)) = [0x75,0x33] by cases win <;> decide +kernel]
  rfl

theorem dec178 (win : Bool) : decode (((x86Image win).drop 178).take (width 178)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 128}) (.reg .rdx), 8⟩ := by
  rw [show (((x86Image win).drop 178).take (width 178)) = [0x48,0x89,0x94,0x24,0x80,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec186 (win : Bool) : decode (((x86Image win).drop 186).take (width 186)) =
    some ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ := by
  rw [show (((x86Image win).drop 186).take (width 186)) = [0x48,0x8d,0x0c,0x17] by cases win <;> decide +kernel]
  rfl

theorem dec190 (win : Bool) : decode (((x86Image win).drop 190).take (width 190)) =
    some ⟨.mov .q (.mem {base := some .rsp, disp := 136}) (.reg .rcx), 8⟩ := by
  rw [show (((x86Image win).drop 190).take (width 190)) = [0x48,0x89,0x8c,0x24,0x88,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec198 (win : Bool) : decode (((x86Image win).drop 198).take (width 198)) =
    some ⟨.lea .q .rdx {base := some .rsp, disp := 128}, 8⟩ := by
  rw [show (((x86Image win).drop 198).take (width 198)) = [0x48,0x8d,0x94,0x24,0x80,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec206 (win : Bool) : decode (((x86Image win).drop 206).take (width 206)) =
    some ⟨.call (.rel (-52643)), 5⟩ := by
  rw [show (((x86Image win).drop 206).take (width 206)) = [0xe8,0x5d,0x32,0xff,0xff] by cases win <;> decide +kernel]
  rfl

theorem dec211 (win : Bool) : decode (((x86Image win).drop 211).take (width 211)) =
    some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 128}), 8⟩ := by
  rw [show (((x86Image win).drop 211).take (width 211)) = [0x48,0x8b,0x94,0x24,0x80,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec219 (win : Bool) : decode (((x86Image win).drop 219).take (width 219)) =
    some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 136}), 8⟩ := by
  rw [show (((x86Image win).drop 219).take (width 219)) = [0x48,0x8b,0x84,0x24,0x88,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec227 (win : Bool) : decode (((x86Image win).drop 227).take (width 227)) =
    some ⟨.jmp (.rel 8), 2⟩ := by
  rw [show (((x86Image win).drop 227).take (width 227)) = [0xeb,0x08] by cases win <;> decide +kernel]
  rfl

theorem dec229 (win : Bool) : decode (((x86Image win).drop 229).take (width 229)) =
    some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ := by
  rw [show (((x86Image win).drop 229).take (width 229)) = [0x48,0x89,0xd1] by cases win <;> decide +kernel]
  rfl

theorem dec232 (win : Bool) : decode (((x86Image win).drop 232).take (width 232)) =
    some ⟨.repstrop .rep .movs .b, 2⟩ := by
  rw [show (((x86Image win).drop 232).take (width 232)) = [0xf3,0xa4] by cases win <;> decide +kernel]
  rfl

theorem dec234 (win : Bool) : decode (((x86Image win).drop 234).take (width 234)) =
    some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ := by
  rw [show (((x86Image win).drop 234).take (width 234)) = [0x48,0x89,0xf8] by cases win <;> decide +kernel]
  rfl

theorem dec237 (win : Bool) : decode (((x86Image win).drop 237).take (width 237)) =
    some ⟨.bin .or .q (.mem {base := some .rbp}) (.imm 3), 5⟩ := by
  rw [show (((x86Image win).drop 237).take (width 237)) = [0x48,0x83,0x4d,0x00,0x03] by cases win <;> decide +kernel]
  rfl

theorem dec242 (win : Bool) : decode (((x86Image win).drop 242).take (width 242)) =
    some ⟨.bin .add .q (.reg .rsp) (.imm 152), 7⟩ := by
  rw [show (((x86Image win).drop 242).take (width 242)) = [0x48,0x81,0xc4,0x98,0x00,0x00,0x00] by cases win <;> decide +kernel]
  rfl

theorem dec249 (win : Bool) : decode (((x86Image win).drop 249).take (width 249)) =
    some ⟨.pop .q (.reg .r15), 2⟩ := by
  rw [show (((x86Image win).drop 249).take (width 249)) = [0x41,0x5f] by cases win <;> decide +kernel]
  rfl

theorem dec251 (win : Bool) : decode (((x86Image win).drop 251).take (width 251)) =
    some ⟨.pop .q (.reg .r14), 2⟩ := by
  rw [show (((x86Image win).drop 251).take (width 251)) = [0x41,0x5e] by cases win <;> decide +kernel]
  rfl

theorem dec253 (win : Bool) : decode (((x86Image win).drop 253).take (width 253)) =
    some ⟨.pop .q (.reg .r13), 2⟩ := by
  rw [show (((x86Image win).drop 253).take (width 253)) = [0x41,0x5d] by cases win <;> decide +kernel]
  rfl

theorem dec255 (win : Bool) : decode (((x86Image win).drop 255).take (width 255)) =
    some ⟨.pop .q (.reg .r12), 2⟩ := by
  rw [show (((x86Image win).drop 255).take (width 255)) = [0x41,0x5c] by cases win <;> decide +kernel]
  rfl

theorem dec257 (win : Bool) : decode (((x86Image win).drop 257).take (width 257)) =
    some ⟨.pop .q (.reg .rbp), 1⟩ := by
  rw [show (((x86Image win).drop 257).take (width 257)) = [0x5d] by cases win <;> decide +kernel]
  rfl

theorem dec258 (win : Bool) : decode (((x86Image win).drop 258).take (width 258)) =
    some ⟨.pop .q (.reg .rbx), 1⟩ := by
  rw [show (((x86Image win).drop 258).take (width 258)) = [0x5b] by cases win <;> decide +kernel]
  rfl

theorem dec259 (win : Bool) : decode (((x86Image win).drop 259).take (width 259)) =
    some ⟨.ret, 1⟩ := by
  rw [show (((x86Image win).drop 259).take (width 259)) = [0xc3] by cases win <;> decide +kernel]
  rfl

end Quic.InitialInstall.X86_64
