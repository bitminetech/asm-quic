import X86.Semantics
import Expected.QuicStreamCloseImages

namespace Quic.StreamClose.X86_64

open X86
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

def encodings : List (Nat × List UInt8 × Instr) :=
  [(0, [0x53], ⟨.push .q (.reg .rbx), 1⟩),
   (1, [0x48, 0x83, 0xec, 0x10], ⟨.bin .sub .q (.reg .rsp) (.imm 16), 4⟩),
   (5, [0x48, 0x89, 0xf3], ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩),
   (8, [0x48, 0x8d, 0x77, 0x10], ⟨.lea .q .rsi {base := some .rdi, disp := 16}, 4⟩),
   (12, [0x48, 0x89, 0xdf], ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩),
   (15, [0x48, 0x89, 0xe2], ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩),
   (18, [0xe8, 0xa9, 0x48, 0xff, 0xff], ⟨.call (.rel (-46935)), 5⟩),
   (23, [0x48, 0x8b, 0x0c, 0x24], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩),
   (27, [0x48, 0x85, 0xc9], ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩),
   (30, [0x74, 0x06], ⟨.jcc .e 6, 2⟩),
   (32, [0x48, 0x83, 0x4c, 0x0b, 0x30, 0x10], ⟨.bin .or .q (.mem {base := some .rbx,index := some .rcx,disp := 48}) (.imm 16), 6⟩),
   (38, [0x48, 0x83, 0xc4, 0x10], ⟨.bin .add .q (.reg .rsp) (.imm 16), 4⟩),
   (42, [0x5b], ⟨.pop .q (.reg .rbx), 1⟩),
   (43, [0xc3], ⟨.ret, 1⟩)]

def body : List UInt8 := encodings.flatMap fun (_, bytes, _) => bytes

def addr (base : Val) (offset : Nat) : Val := base + BitVec.ofNat 64 offset

def liveBytes (m : Mem) (a : Val) (n : Nat) : List UInt8 :=
  (List.range n).map (fun i => UInt8.ofBitVec (m.read (addr a i)))

def fetchBody (base : Val) (s : Cpu) : Option Instr :=
  match encodings.find? (fun row => row.1 == (s.rip - base).toNat) with
  | none => none
  | some (_, bytes, inst) =>
    if liveBytes s.mem s.rip inst.len == bytes then some inst else none

def offsets := [0,1,5,8,12,15,18,23,27,30,32,38,42,43]

end Quic.StreamClose.X86_64
