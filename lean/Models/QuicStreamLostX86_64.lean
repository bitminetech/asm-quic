import X86.Semantics
import Expected.QuicStreamLostImages

namespace Quic.StreamLoss.X86_64

open X86
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

/-- Instruction addresses and encodings in the linked stream loss body. -/
def encodings : List (Nat × List UInt8 × Instr) :=
  [(0x0, [0x53], ⟨.push .q (.reg .rbx), 1⟩),
   (0x1, [0x55], ⟨.push .q (.reg .rbp), 1⟩),
   (0x2, [0x41, 0x54], ⟨.push .q (.reg .r12), 2⟩),
   (0x4, [0x41, 0x55], ⟨.push .q (.reg .r13), 2⟩),
   (0x6, [0x41, 0x56], ⟨.push .q (.reg .r14), 2⟩),
   (0x8, [0x41, 0x57], ⟨.push .q (.reg .r15), 2⟩),
   (0xa, [0x48, 0x83, 0xec, 0x48], ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩),
   (0xe, [0x48, 0x89, 0xfd], ⟨.mov .q (.reg .rbp) (.reg .rdi), 3⟩),
   (0x11, [0x4c, 0x8b, 0x26], ⟨.mov .q (.reg .r12) (.mem { base := some .rsi }), 3⟩),
   (0x14, [0x4c, 0x8b, 0x6e, 0x08], ⟨.mov .q (.reg .r13) (.mem { base := some .rsi, disp := 8 }), 4⟩),
   (0x18, [0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   (0x1a, [0xf7, 0x45, 0x30, 0x00, 0x08, 0x00, 0x00], ⟨.bin .test .d (.mem { base := some .rbp, disp := 48 }) (.imm 2048), 7⟩),
   (0x21, [0x75, 0x4d], ⟨.jcc .ne 77, 2⟩),
   (0x23, [0x48, 0x83, 0x7e, 0x10, 0x00], ⟨.bin .cmp .q (.mem { base := some .rsi, disp := 16 }) (.imm 0), 5⟩),
   (0x28, [0x74, 0x12], ⟨.jcc .e 18, 2⟩),
   (0x2a, [0x48, 0x83, 0xbd, 0xc8, 0x00, 0x00, 0x00, 0x00], ⟨.bin .cmp .q (.mem { base := some .rbp, disp := 200 }) (.imm 0), 8⟩),
   (0x32, [0x78, 0x08], ⟨.jcc .s 8, 2⟩),
   (0x34, [0x48, 0x81, 0x4d, 0x30, 0x80, 0x00, 0x00, 0x00], ⟨.bin .or .q (.mem { base := some .rbp, disp := 48 }) (.imm 128), 8⟩),
   (0x3c, [0x48, 0x8b, 0x4d, 0x70], ⟨.mov .q (.reg .rcx) (.mem { base := some .rbp, disp := 112 }), 4⟩),
   (0x40, [0x49, 0x39, 0xcc], ⟨.bin .cmp .q (.reg .r12) (.reg .rcx), 3⟩),
   (0x43, [0x4c, 0x0f, 0x42, 0xe1], ⟨.cmov .b .q .r12 (.reg .rcx), 4⟩),
   (0x47, [0x4d, 0x39, 0xec], ⟨.bin .cmp .q (.reg .r12) (.reg .r13), 3⟩),
   (0x4a, [0x73, 0x24], ⟨.jcc .ae 36, 2⟩),
   (0x4c, [0x48, 0x8d, 0xbd, 0x80, 0x00, 0x00, 0x00], ⟨.lea .q .rdi { base := some .rbp, disp := 128 }, 7⟩),
   (0x53, [0x4c, 0x89, 0x64, 0x24, 0x20], ⟨.mov .q (.mem { base := some .rsp, disp := 32 }) (.reg .r12), 5⟩),
   (0x58, [0x4c, 0x89, 0x6c, 0x24, 0x28], ⟨.mov .q (.mem { base := some .rsp, disp := 40 }) (.reg .r13), 5⟩),
   (0x5d, [0x48, 0xc7, 0x44, 0x24, 0x30, 0x04, 0x00, 0x00, 0x00], ⟨.mov .q (.mem { base := some .rsp, disp := 48 }) (.imm 4), 9⟩),
   (0x66, [0x48, 0x8d, 0x74, 0x24, 0x20], ⟨.lea .q .rsi { base := some .rsp, disp := 32 }, 5⟩),
   (0x6b, [0xe8, 0x20, 0x00, 0x00, 0x00], ⟨.call (.rel 32), 5⟩),
   (0x70, [0x48, 0x83, 0xc4, 0x48], ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩),
   (0x74, [0x41, 0x5f], ⟨.pop .q (.reg .r15), 2⟩),
   (0x76, [0x41, 0x5e], ⟨.pop .q (.reg .r14), 2⟩),
   (0x78, [0x41, 0x5d], ⟨.pop .q (.reg .r13), 2⟩),
   (0x7a, [0x41, 0x5c], ⟨.pop .q (.reg .r12), 2⟩),
   (0x7c, [0x5d], ⟨.pop .q (.reg .rbp), 1⟩),
   (0x7d, [0x5b], ⟨.pop .q (.reg .rbx), 1⟩),
   (0x7e, [0xc3], ⟨.ret, 1⟩)]

def body : List UInt8 := encodings.flatMap fun (_, bytes, _) => bytes

def addr (base : Val) (offset : Nat) : Val := base + BitVec.ofNat 64 offset

def liveBytes (m : Mem) (a : Val) (n : Nat) : List UInt8 :=
  (List.range n).map (fun i => UInt8.ofBitVec (m.read (addr a i)))

def fetchBody (base : Val) (s : Cpu) : Option Instr :=
  match encodings.find? (fun row => row.1 == (s.rip - base).toNat) with
  | none => none
  | some (_, bytes, inst) =>
    if liveBytes s.mem s.rip inst.len == bytes then some inst else none

def offsets : List Nat := [0,1,2,4,6,8,10,14,17,20,24,26,33,35,40,42,50,52,60,64,67,71,74,76,83,88,93,102,107,112,116,118,120,122,124,125,126]
def Image (b : Val) (m : Mem) := ∀ j < body.length, m.read (addr b j) = body[j]!.toBitVec

abbrev Access := Val × Nat × Option (Val × Nat) × Option (Val × Nat)

def observe (s : Cpu) (i : Instr) : Access :=
  let next := addr s.rip i.len
  let atPC := fun read write => (s.rip, i.len, read, write)
  match i.op with
  | .push .q _ | .call _ => atPC none (some (s.regs.rsp - 8, 8))
  | .pop .q _ | .ret => atPC (some (s.regs.rsp, 8)) none
  | .mov .q _ (.mem ea) | .bin _ .q _ (.mem ea) | .bin .cmp .q (.mem ea) _ =>
    atPC (some (ea.addr s next, 8)) none
  | .bin .test .d (.mem ea) _ => atPC (some (ea.addr s next, 4)) none
  | .bin .or .q (.mem ea) _ =>
    atPC (some (ea.addr s next, 8)) (some (ea.addr s next, 8))
  | .mov .q (.mem ea) _ => atPC none (some (ea.addr s next, 8))
  | _ => atPC none none

theorem linkedBytes : Quic.StreamLost.Linked.x86Bytes = body ∧ Quic.StreamLost.Linked.x86Offsets = offsets := by decide +kernel

end Quic.StreamLoss.X86_64
