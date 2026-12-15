import Expected.QuicV2Baseline
import Expected.QuicVgetX86_64Baseline

namespace Quic.V2.X86_64
open X86 Quic.Baseline
open Quic.Vget (TraceEvent)

def atOffset (b : Val) (i : Nat) := b + BitVec.ofNat 64 i

def encodings : List (List UInt8 × Instr) :=
  [([0x53], ⟨.push .q (.reg .rbx), 1⟩),
   ([0x55], ⟨.push .q (.reg .rbp), 1⟩),
   ([0x41, 0x54], ⟨.push .q (.reg .r12), 2⟩),
   ([0x41, 0x55], ⟨.push .q (.reg .r13), 2⟩),
   ([0x41, 0x56], ⟨.push .q (.reg .r14), 2⟩),
   ([0x41, 0x57], ⟨.push .q (.reg .r15), 2⟩),
   ([0x48, 0x83, 0xec, 0x58], ⟨.bin .sub .q (.reg .rsp) (.imm 88), 4⟩),
   ([0x48, 0x89, 0xfb], ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩),
   ([0x48, 0x8b, 0x2e], ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi}), 3⟩),
   ([0x48, 0x01, 0xdd], ⟨.bin .add .q (.reg .rbp) (.reg .rbx), 3⟩),
   ([0x49, 0x89, 0xd4], ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩),
   ([0x48, 0x8d, 0x54, 0x24, 0x30], ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩),
   ([0xe8, 0x6c, 0x1d, 0xff, 0xff], ⟨.call (.rel (-58004)), 5⟩),
   ([0x48, 0x85, 0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x0f, 0x85, 0x9f, 0x00, 0x00, 0x00], ⟨.jcc .ne 159, 6⟩),
   ([0x4c, 0x8b, 0x6c, 0x24, 0x38], ⟨.mov .q (.reg .r13) (.mem {base := some .rsp, disp := 56}), 5⟩),
   ([0x48, 0x8b, 0x7c, 0x24, 0x30], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 48}), 5⟩),
   ([0x48, 0x01, 0xdf], ⟨.bin .add .q (.reg .rdi) (.reg .rbx), 3⟩),
   ([0x48, 0x89, 0xee], ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩),
   ([0x48, 0x39, 0xf7], ⟨.bin .cmp .q (.reg .rdi) (.reg .rsi), 3⟩),
   ([0x73, 0x67], ⟨.jcc .ae 103, 2⟩),
   ([0x48, 0x89, 0x7c, 0x24, 0x40], ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdi), 5⟩),
   ([0x48, 0x89, 0x74, 0x24, 0x48], ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rsi), 5⟩),
   ([0x49, 0x89, 0xf0], ⟨.mov .q (.reg .r8) (.reg .rsi), 3⟩),
   ([0x49, 0x29, 0xf8], ⟨.bin .sub .q (.reg .r8) (.reg .rdi), 3⟩),
   ([0xb9, 0x08, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rcx) (.imm 8), 5⟩),
   ([0x49, 0x39, 0xc8], ⟨.bin .cmp .q (.reg .r8) (.reg .rcx), 3⟩),
   ([0x4c, 0x0f, 0x47, 0xc1], ⟨.cmov .a .q .r8 (.reg .rcx), 4⟩),
   ([0x4c, 0x89, 0x44, 0x24, 0x28], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .r8), 5⟩),
   ([0x45, 0x31, 0xc9], ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩),
   ([0x42, 0x8a, 0x04, 0x0f], ⟨.mov .b (.reg .rax) (.mem {base := some .rdi, index := some .r9}), 4⟩),
   ([0x42, 0x88, 0x44, 0x0c, 0x20], ⟨.mov .b (.mem {base := some .rsp, index := some .r9, disp := 32}) (.reg .rax), 5⟩),
   ([0x49, 0xff, 0xc1], ⟨.un .inc .q (.reg .r9), 3⟩),
   ([0x4d, 0x39, 0xc1], ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩),
   ([0x72, 0xef], ⟨.jcc .b (-17), 2⟩),
   ([0x48, 0x8d, 0x7c, 0x24, 0x20], ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩),
   ([0x48, 0x8d, 0x74, 0x24, 0x28], ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩),
   ([0x48, 0x8d, 0x54, 0x24, 0x30], ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩),
   ([0xe8, 0x05, 0x1d, 0xff, 0xff], ⟨.call (.rel (-58107)), 5⟩),
   ([0x48, 0x8b, 0x7c, 0x24, 0x40], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 64}), 5⟩),
   ([0x48, 0x8b, 0x74, 0x24, 0x48], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 72}), 5⟩),
   ([0x48, 0x85, 0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x75, 0x0f], ⟨.jcc .ne 15, 2⟩),
   ([0x48, 0x8b, 0x44, 0x24, 0x30], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 48}), 5⟩),
   ([0x48, 0x01, 0xf8], ⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩),
   ([0x48, 0x8b, 0x54, 0x24, 0x38], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 56}), 5⟩),
   ([0xeb, 0x04], ⟨.jmp (.rel 4), 2⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x31, 0xd2], ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩),
   ([0x48, 0x85, 0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x74, 0x15], ⟨.jcc .e 21, 2⟩),
   ([0x48, 0x29, 0xd8], ⟨.bin .sub .q (.reg .rax) (.reg .rbx), 3⟩),
   ([0x4d, 0x89, 0x2c, 0x24], ⟨.mov .q (.mem {base := some .r12}) (.reg .r13), 4⟩),
   ([0x49, 0x89, 0x54, 0x24, 0x08], ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .rdx), 5⟩),
   ([0x49, 0x89, 0x44, 0x24, 0x10], ⟨.mov .q (.mem {base := some .r12, disp := 16}) (.reg .rax), 5⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xeb, 0x05], ⟨.jmp (.rel 5), 2⟩),
   ([0xb8, 0x02, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 2), 5⟩),
   ([0x48, 0x83, 0xc4, 0x58], ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩),
   ([0x41, 0x5f], ⟨.pop .q (.reg .r15), 2⟩),
   ([0x41, 0x5e], ⟨.pop .q (.reg .r14), 2⟩),
   ([0x41, 0x5d], ⟨.pop .q (.reg .r13), 2⟩),
   ([0x41, 0x5c], ⟨.pop .q (.reg .r12), 2⟩),
   ([0x5d], ⟨.pop .q (.reg .rbp), 1⟩),
   ([0x5b], ⟨.pop .q (.reg .rbx), 1⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := encodings.flatMap Prod.fst

def offsets : List Nat := [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 23, 26, 31, 36, 39, 45, 50, 55, 58, 61, 64, 66, 71, 76, 79, 82, 87, 90, 94, 99, 102, 106, 111, 114, 117, 119, 124, 129, 134, 139, 144, 149, 152, 154, 159, 162, 167, 169, 171, 173, 176, 178, 181, 185, 190, 195, 197, 199, 204, 208, 210, 212, 214, 216, 217, 218]

def decoder (b : List UInt8) : Option Instr :=
  (encodings.find? (fun row => row.1 == b)).map Prod.snd

def width (offset : Nat) : Nat :=
  ((encodings[offsets.idxOf offset]?).map (fun row => row.1.length)).getD 0

def fetch (base : Val) (s : Cpu) : Option Instr :=
  decoder ((List.range (width (s.rip - base).toNat)).map
    (fun i => UInt8.ofBitVec (s.mem.read (atOffset s.rip i))))

def observe (i : Instr) (s : Cpu) : TraceEvent :=
  let next := atOffset s.rip i.len
  match i.op with
  | .mov .q _ (.mem ea) | .bin .cmp .q (.mem ea) _ => (s.rip, some (ea.addr s next, 8), none)
  | .mov .b _ (.mem ea) => (s.rip, some (ea.addr s next, 1), none)
  | .mov .q (.mem ea) _ => (s.rip, none, some (ea.addr s next, 8))
  | .mov .b (.mem ea) _ => (s.rip, none, some (ea.addr s next, 1))
  | .mov .w (.mem ea) _ => (s.rip, none, some (ea.addr s next, 2))
  | .push .. | .call .. => (s.rip, none, some (s.regs.rsp - 8, 8))
  | .pop .. | .ret => (s.rip, some (s.regs.rsp, 8), none)
  | _ => (s.rip, none, none)

def Image (base : Val) (s : Cpu) :=
  ∀ j < image.length, s.mem.read (atOffset base j) = image[j]!.toBitVec

end Quic.V2.X86_64
