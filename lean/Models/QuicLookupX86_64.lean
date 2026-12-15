import X86.Semantics
import Expected.QuicLookupImages

namespace Quic.Lookup.X86_64

open X86
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

open Quic.Slot (TableKind)
def encodings : TableKind → List (Nat × List UInt8 × Instr)
  | .connection =>
    [(0, [0x48, 0x83, 0xec, 0x08], ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩),
     (4, [0x49, 0x89, 0xd1], ⟨.mov .q (.reg .r9) (.reg .rdx), 3⟩),
     (7, [0x48, 0x89, 0xf1], ⟨.mov .q (.reg .rcx) (.reg .rsi), 3⟩),
     (10, [0x49, 0x89, 0xf8], ⟨.mov .q (.reg .r8) (.reg .rdi), 3⟩),
     (13, [0x48, 0xc7, 0x04, 0x24, 0xd8, 0x09, 0x00, 0x00], ⟨.mov .q (.mem {base := some .rsp}) (.imm 2520), 8⟩),
     (21, [0x48, 0x89, 0xe2], ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩),
     (24, [0x49, 0x8d, 0xb0, 0x98, 0x03, 0x00, 0x00], ⟨.lea .q .rsi {base := some .r8, disp := 920}, 7⟩),
     (31, [0x49, 0x8d, 0xb8, 0x90, 0x03, 0x00, 0x00], ⟨.lea .q .rdi {base := some .r8, disp := 912}, 7⟩),
     (38, [0xe8, 0xa5, 0xff, 0xff, 0xff], ⟨.call (.rel (-91)), 5⟩),
     (43, [0x48, 0x83, 0xc4, 0x08], ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩),
     (47, [0xc3], ⟨.ret, 1⟩)]
  | .stream =>
    [(0, [0x48, 0x83, 0xec, 0x08], ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩),
     (4, [0x49, 0x89, 0xd1], ⟨.mov .q (.reg .r9) (.reg .rdx), 3⟩),
     (7, [0x48, 0x89, 0xf1], ⟨.mov .q (.reg .rcx) (.reg .rsi), 3⟩),
     (10, [0x49, 0x89, 0xf8], ⟨.mov .q (.reg .r8) (.reg .rdi), 3⟩),
     (13, [0x48, 0xc7, 0x04, 0x24, 0x60, 0x01, 0x00, 0x00], ⟨.mov .q (.mem {base := some .rsp}) (.imm 352), 8⟩),
     (21, [0x48, 0x89, 0xe2], ⟨.mov .q (.reg .rdx) (.reg .rsp), 3⟩),
     (24, [0x49, 0x8d, 0xb0, 0xa8, 0x03, 0x00, 0x00], ⟨.lea .q .rsi {base := some .r8, disp := 936}, 7⟩),
     (31, [0x49, 0x8d, 0xb8, 0xa0, 0x03, 0x00, 0x00], ⟨.lea .q .rdi {base := some .r8, disp := 928}, 7⟩),
     (38, [0xe8, 0x55, 0xff, 0xff, 0xff], ⟨.call (.rel (-171)), 5⟩),
     (43, [0x48, 0x83, 0xc4, 0x08], ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩),
     (47, [0xc3], ⟨.ret, 1⟩)]

variable (k : TableKind)
def body : List UInt8 := (encodings k).flatMap fun (_, bytes, _) => bytes

def addr (base : Val) (offset : Nat) : Val := base + BitVec.ofNat 64 offset

def liveBytes (m : Mem) (a : Val) (n : Nat) : List UInt8 :=
  (List.range n).map (fun i => UInt8.ofBitVec (m.read (addr a i)))

def fetchBody (base : Val) (s : Cpu) : Option Instr :=
  match (encodings k).find? (fun row => row.1 == (s.rip - base).toNat) with
  | none => none
  | some (_, bytes, inst) =>
    if liveBytes s.mem s.rip inst.len == bytes then some inst else none

def offsets := [0,4,7,10,13,21,24,31,38,43,47]

end Quic.Lookup.X86_64
