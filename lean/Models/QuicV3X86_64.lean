import X86.Semantics
import Expected.QuicV3Images

namespace Quic.V3.X86_64

open X86
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

def encodings : List (Nat × List UInt8 × Instr) :=
  [(0, [0x4c, 0x8b, 0x16], ⟨.mov .q (.reg .r10) (.mem {base := some .rsi}), 3⟩),
   (3, [0x48, 0x8b, 0x76, 0x08], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi, disp := 8}), 4⟩),
   (7, [0x41, 0xbb, 0x03, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .r11) (.imm 3), 6⟩),
   (13, [0x49, 0x39, 0xf2], ⟨.bin .cmp .q (.reg .r10) (.reg .rsi), 3⟩),
   (16, [0x73, 0x51], ⟨.jcc .ae 81, 2⟩),
   (18, [0x42, 0x0f, 0xb6, 0x0c, 0x17], ⟨.movx .zero .d .b .rcx (.mem {base := some .rdi, index := some .r10}), 5⟩),
   (23, [0x41, 0x89, 0xc9], ⟨.mov .d (.reg .r9) (.reg .rcx), 3⟩),
   (26, [0xc1, 0xe9, 0x06], ⟨.shift .shr .d (.reg .rcx) (.imm8 6), 3⟩),
   (29, [0x41, 0xb8, 0x01, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .r8) (.imm 1), 6⟩),
   (35, [0x49, 0xd3, 0xe0], ⟨.shift .shl .q (.reg .r8) .cl, 3⟩),
   (38, [0x48, 0x89, 0xf0], ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩),
   (41, [0x4c, 0x29, 0xd0], ⟨.bin .sub .q (.reg .rax) (.reg .r10), 3⟩),
   (44, [0x4c, 0x39, 0xc0], ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩),
   (47, [0x72, 0x32], ⟨.jcc .b 50, 2⟩),
   (49, [0x4d, 0x01, 0xd0], ⟨.bin .add .q (.reg .r8) (.reg .r10), 3⟩),
   (52, [0x41, 0x83, 0xe1, 0x3f], ⟨.bin .and .d (.reg .r9) (.imm 63), 4⟩),
   (56, [0x49, 0xff, 0xc2], ⟨.un .inc .q (.reg .r10), 3⟩),
   (59, [0x4d, 0x39, 0xc2], ⟨.bin .cmp .q (.reg .r10) (.reg .r8), 3⟩),
   (62, [0x73, 0x11], ⟨.jcc .ae 17, 2⟩),
   (64, [0x49, 0xc1, 0xe1, 0x08], ⟨.shift .shl .q (.reg .r9) (.imm8 8), 4⟩),
   (68, [0x42, 0x0f, 0xb6, 0x0c, 0x17], ⟨.movx .zero .d .b .rcx (.mem {base := some .rdi, index := some .r10}), 5⟩),
   (73, [0x49, 0x09, 0xc9], ⟨.bin .or .q (.reg .r9) (.reg .rcx), 3⟩),
   (76, [0x49, 0xff, 0xc2], ⟨.un .inc .q (.reg .r10), 3⟩),
   (79, [0xeb, 0xea], ⟨.jmp (.rel (-22)), 2⟩),
   (81, [0x4c, 0x89, 0x0a], ⟨.mov .q (.mem {base := some .rdx}) (.reg .r9), 3⟩),
   (84, [0x48, 0x83, 0xc2, 0x08], ⟨.bin .add .q (.reg .rdx) (.imm 8), 4⟩),
   (88, [0x49, 0xff, 0xcb], ⟨.un .dec .q (.reg .r11), 3⟩),
   (91, [0x75, 0xb0], ⟨.jcc .ne (-80), 2⟩),
   (93, [0x4c, 0x89, 0x12], ⟨.mov .q (.mem {base := some .rdx}) (.reg .r10), 3⟩),
   (96, [0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   (98, [0xc3], ⟨.ret, 1⟩),
   (99, [0xb8, 0x02, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 2), 5⟩),
   (104, [0xc3], ⟨.ret, 1⟩)]

def body : List UInt8 := encodings.flatMap fun (_, bytes, _) => bytes

def addr (base : Val) (offset : Nat) : Val := base + BitVec.ofNat 64 offset

def liveBytes (m : Mem) (a : Val) (n : Nat) : List UInt8 :=
  (List.range n).map (fun i => UInt8.ofBitVec (m.read (addr a i)))

def fetchBody (base : Val) (s : Cpu) : Option Instr :=
  match encodings.find? (fun row => row.1 == (s.rip - base).toNat) with
  | none => none
  | some (_, bytes, inst) =>
    if liveBytes s.mem s.rip inst.len == bytes then some inst else none

def offsets := [0,3,7,13,16,18,23,26,29,35,38,41,44,47,49,52,56,59,62,64,68,73,76,79,81,84,88,91,93,96,98,99,104]

end Quic.V3.X86_64
