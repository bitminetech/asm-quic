import X86.Semantics
import Expected.QuicCheckEventImages

namespace Quic.CheckEvent.X86_64

open X86
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

def encodings : List (Nat × List UInt8 × Instr) :=
  [(0, [0x48, 0x83, 0xec, 0x08], ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩),
   (4, [0x48, 0x8b, 0x0e], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩),
   (7, [0x48, 0x83, 0xf9, 0x10], ⟨.bin .cmp .q (.reg .rcx) (.imm 16), 4⟩),
   (11, [0x0f, 0x82, 0xd9, 0x00, 0x00, 0x00], ⟨.jcc .b 217, 6⟩),
   (17, [0x4c, 0x8b, 0x07], ⟨.mov .q (.reg .r8) (.mem {base := some .rdi}), 3⟩),
   (20, [0x49, 0x83, 0xf8, 0x10], ⟨.bin .cmp .q (.reg .r8) (.imm 16), 4⟩),
   (24, [0x0f, 0x82, 0xcc, 0x00, 0x00, 0x00], ⟨.jcc .b 204, 6⟩),
   (30, [0x49, 0xf7, 0xc0, 0x07, 0x00, 0x00, 0x00], ⟨.bin .test .q (.reg .r8) (.imm 7), 7⟩),
   (37, [0x0f, 0x85, 0xbf, 0x00, 0x00, 0x00], ⟨.jcc .ne 191, 6⟩),
   (43, [0x4c, 0x39, 0xc1], ⟨.bin .cmp .q (.reg .rcx) (.reg .r8), 3⟩),
   (46, [0x0f, 0x82, 0xb6, 0x00, 0x00, 0x00], ⟨.jcc .b 182, 6⟩),
   (52, [0x48, 0x8b, 0x47, 0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 8}), 4⟩),
   (56, [0x48, 0x83, 0xf8, 0x01], ⟨.bin .cmp .q (.reg .rax) (.imm 1), 4⟩),
   (60, [0x74, 0x29], ⟨.jcc .e 41, 2⟩),
   (62, [0x48, 0x83, 0xf8, 0x02], ⟨.bin .cmp .q (.reg .rax) (.imm 2), 4⟩),
   (66, [0x74, 0x4c], ⟨.jcc .e 76, 2⟩),
   (68, [0x48, 0x83, 0xf8, 0x03], ⟨.bin .cmp .q (.reg .rax) (.imm 3), 4⟩),
   (72, [0x74, 0x64], ⟨.jcc .e 100, 2⟩),
   (74, [0x48, 0x83, 0xf8, 0x04], ⟨.bin .cmp .q (.reg .rax) (.imm 4), 4⟩),
   (78, [0x74, 0x66], ⟨.jcc .e 102, 2⟩),
   (80, [0x48, 0x83, 0xf8, 0x05], ⟨.bin .cmp .q (.reg .rax) (.imm 5), 4⟩),
   (84, [0x74, 0x75], ⟨.jcc .e 117, 2⟩),
   (86, [0x48, 0x83, 0xf8, 0x06], ⟨.bin .cmp .q (.reg .rax) (.imm 6), 4⟩),
   (90, [0x74, 0x77], ⟨.jcc .e 119, 2⟩),
   (92, [0x48, 0x83, 0xf8, 0x07], ⟨.bin .cmp .q (.reg .rax) (.imm 7), 4⟩),
   (96, [0x74, 0x71], ⟨.jcc .e 113, 2⟩),
   (98, [0xe9, 0x83, 0x00, 0x00, 0x00], ⟨.jmp (.rel 131), 5⟩),
   (103, [0x49, 0x83, 0xf8, 0x40], ⟨.bin .cmp .q (.reg .r8) (.imm 64), 4⟩),
   (107, [0x72, 0x7d], ⟨.jcc .b 125, 2⟩),
   (109, [0x48, 0x8b, 0x47, 0x38], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 56}), 4⟩),
   (113, [0x48, 0x3d, 0x00, 0x00, 0x01, 0x00], ⟨.bin .cmp .q (.reg .rax) (.imm 65536), 6⟩),
   (119, [0x73, 0x71], ⟨.jcc .ae 113, 2⟩),
   (121, [0x48, 0x83, 0xc0, 0x40], ⟨.bin .add .q (.reg .rax) (.imm 64), 4⟩),
   (125, [0x49, 0x39, 0xc0], ⟨.bin .cmp .q (.reg .r8) (.reg .rax), 3⟩),
   (128, [0x72, 0x68], ⟨.jcc .b 104, 2⟩),
   (130, [0x48, 0x8d, 0x7f, 0x18], ⟨.lea .q .rdi {base := some .rdi, disp := 24}, 4⟩),
   (134, [0x48, 0x89, 0xd6], ⟨.mov .q (.reg .rsi) (.reg .rdx), 3⟩),
   (137, [0xe8, 0x42, 0xff, 0xff, 0xff], ⟨.call (.rel (-190)), 5⟩),
   (142, [0xeb, 0x61], ⟨.jmp (.rel 97), 2⟩),
   (144, [0x49, 0x83, 0xf8, 0x78], ⟨.bin .cmp .q (.reg .r8) (.imm 120), 4⟩),
   (148, [0x75, 0x54], ⟨.jcc .ne 84, 2⟩),
   (150, [0x48, 0x8b, 0x47, 0x40], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 64}), 4⟩),
   (154, [0x48, 0x83, 0xf8, 0x30], ⟨.bin .cmp .q (.reg .rax) (.imm 48), 4⟩),
   (158, [0x77, 0x4a], ⟨.jcc .a 74, 2⟩),
   (160, [0x48, 0x8d, 0x7f, 0x20], ⟨.lea .q .rdi {base := some .rdi, disp := 32}, 4⟩),
   (164, [0x48, 0x89, 0xd6], ⟨.mov .q (.reg .rsi) (.reg .rdx), 3⟩),
   (167, [0xe8, 0x24, 0xff, 0xff, 0xff], ⟨.call (.rel (-220)), 5⟩),
   (172, [0xeb, 0x43], ⟨.jmp (.rel 67), 2⟩),
   (174, [0x49, 0x83, 0xf8, 0x20], ⟨.bin .cmp .q (.reg .r8) (.imm 32), 4⟩),
   (178, [0x75, 0x36], ⟨.jcc .ne 54, 2⟩),
   (180, [0xeb, 0x2d], ⟨.jmp (.rel 45), 2⟩),
   (182, [0x49, 0x83, 0xf8, 0x20], ⟨.bin .cmp .q (.reg .r8) (.imm 32), 4⟩),
   (186, [0x72, 0x2e], ⟨.jcc .b 46, 2⟩),
   (188, [0x48, 0x8b, 0x47, 0x18], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 24}), 4⟩),
   (192, [0x49, 0x83, 0xe8, 0x20], ⟨.bin .sub .q (.reg .r8) (.imm 32), 4⟩),
   (196, [0x49, 0x39, 0xc0], ⟨.bin .cmp .q (.reg .r8) (.reg .rax), 3⟩),
   (199, [0x72, 0x21], ⟨.jcc .b 33, 2⟩),
   (201, [0xeb, 0x18], ⟨.jmp (.rel 24), 2⟩),
   (203, [0x49, 0x83, 0xf8, 0x18], ⟨.bin .cmp .q (.reg .r8) (.imm 24), 4⟩),
   (207, [0x75, 0x19], ⟨.jcc .ne 25, 2⟩),
   (209, [0xeb, 0x10], ⟨.jmp (.rel 16), 2⟩),
   (211, [0x49, 0x83, 0xf8, 0x20], ⟨.bin .cmp .q (.reg .r8) (.imm 32), 4⟩),
   (215, [0x75, 0x11], ⟨.jcc .ne 17, 2⟩),
   (217, [0x48, 0x8b, 0x47, 0x18], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 24}), 4⟩),
   (221, [0x48, 0xc1, 0xe8, 0x3e], ⟨.shift .shr .q (.reg .rax) (.imm8 62), 4⟩),
   (225, [0x75, 0x07], ⟨.jcc .ne 7, 2⟩),
   (227, [0xb8, 0x01, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
   (232, [0xeb, 0x02], ⟨.jmp (.rel 2), 2⟩),
   (234, [0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   (236, [0x48, 0x89, 0x02], ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩),
   (239, [0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   (241, [0x48, 0x83, 0xc4, 0x08], ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩),
   (245, [0xc3], ⟨.ret, 1⟩)]

def body : List UInt8 := encodings.flatMap fun (_, bytes, _) => bytes

def addr (base : Val) (offset : Nat) : Val := base + BitVec.ofNat 64 offset

def liveBytes (m : Mem) (a : Val) (n : Nat) : List UInt8 :=
  (List.range n).map (fun i => UInt8.ofBitVec (m.read (addr a i)))

def fetchBody (base : Val) (s : Cpu) : Option Instr :=
  match encodings.find? (fun row => row.1 == (s.rip - base).toNat) with
  | none => none
  | some (_, bytes, inst) =>
    if liveBytes s.mem s.rip inst.len == bytes then some inst else none

def offsets := [0,4,7,11,17,20,24,30,37,43,46,52,56,60,62,66,68,72,74,78,80,84,86,90,92,96,98,103,107,109,113,119,121,125,128,130,134,137,142,144,148,150,154,158,160,164,167,172,174,178,180,182,186,188,192,196,199,201,203,207,209,211,215,217,221,225,227,232,234,236,239,241,245]

end Quic.CheckEvent.X86_64
