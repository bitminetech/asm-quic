import X86.Semantics
import Expected.QuicConnDeadlineImages

namespace Quic.ConnDeadline.X86_64

open X86
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

def encodings : List (Nat × List UInt8 × Instr) :=
  [(0, [0x53], ⟨.push .q (.reg .rbx), 1⟩),
   (1, [0x55], ⟨.push .q (.reg .rbp), 1⟩),
   (2, [0x41, 0x54], ⟨.push .q (.reg .r12), 2⟩),
   (4, [0x48, 0x83, 0xec, 0x10], ⟨.bin .sub .q (.reg .rsp) (.imm 16), 4⟩),
   (8, [0x48, 0x89, 0xfb], ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩),
   (11, [0x48, 0x89, 0xf5], ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩),
   (14, [0x49, 0x89, 0xd4], ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩),
   (17, [0x48, 0x83, 0x7b, 0x08, 0x05], ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 8}) (.imm 5), 5⟩),
   (22, [0x75, 0x14], ⟨.jcc .ne 20, 2⟩),
   (24, [0x48, 0x8d, 0xbd, 0xd0, 0x00, 0x00, 0x00], ⟨.lea .q .rdi {base := some .rbp, disp := 208}, 7⟩),
   (31, [0x4c, 0x89, 0xe6], ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩),
   (34, [0xe8, 0x59, 0xdb, 0xfe, 0xff], ⟨.call (.rel (-74919)), 5⟩),
   (39, [0xe9, 0x86, 0x00, 0x00, 0x00], ⟨.jmp (.rel 134), 5⟩),
   (44, [0x48, 0x8d, 0xbb, 0x00, 0x09, 0x00, 0x00], ⟨.lea .q .rdi {base := some .rbx, disp := 2304}, 7⟩),
   (51, [0x4c, 0x89, 0xe6], ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩),
   (54, [0xe8, 0x45, 0xdb, 0xfe, 0xff], ⟨.call (.rel (-74939)), 5⟩),
   (59, [0x48, 0x8d, 0xbb, 0x08, 0x09, 0x00, 0x00], ⟨.lea .q .rdi {base := some .rbx, disp := 2312}, 7⟩),
   (66, [0x4c, 0x89, 0xe6], ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩),
   (69, [0xe8, 0x36, 0xdb, 0xfe, 0xff], ⟨.call (.rel (-74954)), 5⟩),
   (74, [0x48, 0x8d, 0xbb, 0x20, 0x09, 0x00, 0x00], ⟨.lea .q .rdi {base := some .rbx, disp := 2336}, 7⟩),
   (81, [0x4c, 0x89, 0xe6], ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩),
   (84, [0xe8, 0x27, 0xdb, 0xfe, 0xff], ⟨.call (.rel (-74969)), 5⟩),
   (89, [0x48, 0x8d, 0xbb, 0x28, 0x09, 0x00, 0x00], ⟨.lea .q .rdi {base := some .rbx, disp := 2344}, 7⟩),
   (96, [0x4c, 0x89, 0xe6], ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩),
   (99, [0xe8, 0x18, 0xdb, 0xfe, 0xff], ⟨.call (.rel (-74984)), 5⟩),
   (104, [0x48, 0x8d, 0xbb, 0xd8, 0x07, 0x00, 0x00], ⟨.lea .q .rdi {base := some .rbx, disp := 2008}, 7⟩),
   (111, [0x4c, 0x89, 0xe6], ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩),
   (114, [0xe8, 0x09, 0xdb, 0xfe, 0xff], ⟨.call (.rel (-74999)), 5⟩),
   (119, [0x48, 0x8d, 0xbb, 0x68, 0x05, 0x00, 0x00], ⟨.lea .q .rdi {base := some .rbx, disp := 1384}, 7⟩),
   (126, [0x4c, 0x89, 0xe6], ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩),
   (129, [0xe8, 0xfa, 0xda, 0xfe, 0xff], ⟨.call (.rel (-75014)), 5⟩),
   (134, [0x48, 0xf7, 0x43, 0x48, 0x10, 0x00, 0x00, 0x00], ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 16), 8⟩),
   (142, [0x75, 0x22], ⟨.jcc .ne 34, 2⟩),
   (144, [0x48, 0x8b, 0x7d, 0x68], ⟨.mov .q (.reg .rdi) (.mem {base := some .rbp, disp := 104}), 4⟩),
   (148, [0x48, 0x69, 0xff, 0xe8, 0x03, 0x00, 0x00], ⟨.imulr .q .rdi (.reg .rdi) (some 1000), 7⟩),
   (155, [0x48, 0x03, 0xbb, 0x18, 0x09, 0x00, 0x00], ⟨.bin .add .q (.reg .rdi) (.mem {base := some .rbx, disp := 2328}), 7⟩),
   (162, [0x48, 0x89, 0x3c, 0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩),
   (166, [0x48, 0x8d, 0x3c, 0x24], ⟨.lea .q .rdi {base := some .rsp}, 4⟩),
   (170, [0x4c, 0x89, 0xe6], ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩),
   (173, [0xe8, 0xce, 0xda, 0xfe, 0xff], ⟨.call (.rel (-75058)), 5⟩),
   (178, [0x48, 0x83, 0xc4, 0x10], ⟨.bin .add .q (.reg .rsp) (.imm 16), 4⟩),
   (182, [0x41, 0x5c], ⟨.pop .q (.reg .r12), 2⟩),
   (184, [0x5d], ⟨.pop .q (.reg .rbp), 1⟩),
   (185, [0x5b], ⟨.pop .q (.reg .rbx), 1⟩),
   (186, [0xc3], ⟨.ret, 1⟩)]

def body : List UInt8 := encodings.flatMap fun (_, bytes, _) => bytes

def addr (base : Val) (offset : Nat) : Val := base + BitVec.ofNat 64 offset

def liveBytes (m : Mem) (a : Val) (n : Nat) : List UInt8 :=
  (List.range n).map (fun i => UInt8.ofBitVec (m.read (addr a i)))

def fetchBody (base : Val) (s : Cpu) : Option Instr :=
  match encodings.find? (fun row => row.1 == (s.rip - base).toNat) with
  | none => none
  | some (_, bytes, inst) =>
    if liveBytes s.mem s.rip inst.len == bytes then some inst else none

def offsets := [0,1,2,4,8,11,14,17,22,24,31,34,39,44,51,54,59,66,69,74,81,84,89,96,99,104,111,114,119,126,129,134,142,144,148,155,162,166,170,173,178,182,184,185,186]

end Quic.ConnDeadline.X86_64
