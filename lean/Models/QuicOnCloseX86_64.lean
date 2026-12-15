import X86.Semantics
import Expected.QuicOnCloseImages

namespace Quic.OnClose.X86_64

open X86
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

def encodings : List (Nat × List UInt8 × Instr) :=
  [(0, [0x53], ⟨.push .q (.reg .rbx), 1⟩),
   (1, [0x48, 0x83, 0xec, 0x10], ⟨.bin .sub .q (.reg .rsp) (.imm 16), 4⟩),
   (5, [0x48, 0x89, 0xf3], ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩),
   (8, [0x48, 0x89, 0x7c, 0x24, 0x08], ⟨.mov .q (.mem {base := some .rsp,disp := 8}) (.reg .rdi), 5⟩),
   (13, [0x48, 0x8d, 0x77, 0x10], ⟨.lea .q .rsi {base := some .rdi,disp := 16}, 4⟩),
   (17, [0x48, 0x89, 0xdf], ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩),
   (20, [0x48, 0x89, 0xe2], ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩),
   (23, [0xe8, 0x74, 0xe1, 0xfe, 0xff], ⟨.call (.rel (-73356)), 5⟩),
   (28, [0x48, 0x8b, 0x0c, 0x24], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩),
   (32, [0x48, 0x85, 0xc9], ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩),
   (35, [0x74, 0x33], ⟨.jcc .e 51, 2⟩),
   (37, [0x48, 0x8d, 0x3c, 0x0b], ⟨.lea .q .rdi {base := some .rbx,index := some .rcx}, 4⟩),
   (41, [0x48, 0x83, 0x7f, 0x08, 0x03], ⟨.bin .cmp .q (.mem {base := some .rdi,disp := 8}) (.imm 3), 5⟩),
   (46, [0x73, 0x28], ⟨.jcc .ae 40, 2⟩),
   (48, [0x48, 0x81, 0x4f, 0x48, 0x00, 0x04, 0x00, 0x00], ⟨.bin .or .q (.mem {base := some .rdi,disp := 72}) (.imm 1024), 8⟩),
   (56, [0x48, 0xc7, 0x04, 0x24, 0x01, 0x00, 0x00, 0x00], ⟨.mov .q (.mem {base := some .rsp}) (.imm 1), 8⟩),
   (64, [0x48, 0x8d, 0xb3, 0xd0, 0x00, 0x00, 0x00], ⟨.lea .q .rsi {base := some .rbx,disp := 208}, 7⟩),
   (71, [0x48, 0x8b, 0x54, 0x24, 0x08], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp,disp := 8}), 5⟩),
   (76, [0x48, 0x83, 0xc2, 0x18], ⟨.bin .add .q (.reg .rdx) (.imm 24), 4⟩),
   (80, [0x48, 0x89, 0xe1], ⟨.mov .q (.reg .rcx) (.reg .rsp), 3⟩),
   (83, [0xe8, 0xd8, 0x7a, 0xff, 0xff], ⟨.call (.rel (-34088)), 5⟩),
   (88, [0x48, 0x83, 0xc4, 0x10], ⟨.bin .add .q (.reg .rsp) (.imm 16), 4⟩),
   (92, [0x5b], ⟨.pop .q (.reg .rbx), 1⟩),
   (93, [0xc3], ⟨.ret, 1⟩)]

def body : List UInt8 := encodings.flatMap fun (_, bytes, _) => bytes

def addr (base : Val) (offset : Nat) : Val := base + BitVec.ofNat 64 offset

def liveBytes (m : Mem) (a : Val) (n : Nat) : List UInt8 :=
  (List.range n).map (fun i => UInt8.ofBitVec (m.read (addr a i)))

def fetchBody (base : Val) (s : Cpu) : Option Instr :=
  match encodings.find? (fun row => row.1 == (s.rip - base).toNat) with
  | none => none
  | some (_, bytes, inst) =>
    if liveBytes s.mem s.rip inst.len == bytes then some inst else none

def offsets := [0,1,5,8,13,17,20,23,28,32,35,37,41,46,48,56,64,71,76,80,83,88,92,93]

end Quic.OnClose.X86_64
