import Expected.QuicSetLossTimerX86_64Artifact
import Expected.QuicPTOPeriodX86_64Equal
import Expected.QuicSpaceX86

namespace Quic.SetLossTimer.X86_64

open X86


/-- Reached instruction encodings of the linked timer image. -/
def decode : List UInt8 → Option Instr
  | 0x53 :: _ => some ⟨.push .q (.reg .rbx), 1⟩
  | 0x55 :: _ => some ⟨.push .q (.reg .rbp), 1⟩
  | 0x41 :: 0x54 :: _ => some ⟨.push .q (.reg .r12), 2⟩
  | 0x41 :: 0x55 :: _ => some ⟨.push .q (.reg .r13), 2⟩
  | 0x48 :: 0x83 :: 0xec :: 0x18 :: _ => some ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩
  | 0x48 :: 0x89 :: 0xfb :: _ => some ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩
  | 0x48 :: 0x89 :: 0x74 :: 0x24 :: 0x10 :: _ => some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rsi), 5⟩
  | 0x49 :: 0xc7 :: 0xc4 :: 0xff :: 0xff :: 0xff :: 0xff :: _ => some ⟨.mov .q (.reg .r12) (.imm (-1)), 7⟩
  | 0x31 :: 0xed :: _ => some ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩
  | 0x48 :: 0x89 :: 0xee :: _ => some ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩
  | 0x48 :: 0x89 :: 0x34 :: 0x24 :: _ => some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rsi), 4⟩
  | 0x48 :: 0x8d :: 0x3c :: 0x24 :: _ => some ⟨.lea .q .rdi {base := some .rsp}, 4⟩
  | 0x48 :: 0x8d :: 0x74 :: 0x24 :: 0x08 :: _ => some ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩
  | 0xe8 :: 0x70 :: 0xed :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-4752)), 5⟩
  | 0x48 :: 0x8b :: 0x44 :: 0x24 :: 0x08 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩
  | 0x48 :: 0x8d :: 0x04 :: 0x03 :: _ => some ⟨.lea .q .rax {base := some .rbx, index := some .rax}, 4⟩
  | 0x48 :: 0x8b :: 0x48 :: 0x38 :: _ => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rax, disp := 56}), 4⟩
  | 0x4c :: 0x39 :: 0xe1 :: _ => some ⟨.bin .cmp .q (.reg .rcx) (.reg .r12), 3⟩
  | 0x73 :: 0x03 :: _ => some ⟨.jcc .ae 3, 2⟩
  | 0x49 :: 0x89 :: 0xcc :: _ => some ⟨.mov .q (.reg .r12) (.reg .rcx), 3⟩
  | 0x48 :: 0xff :: 0xc5 :: _ => some ⟨.un .inc .q (.reg .rbp), 3⟩
  | 0x48 :: 0x83 :: 0xfd :: 0x03 :: _ => some ⟨.bin .cmp .q (.reg .rbp) (.imm 3), 4⟩
  | 0x72 :: 0xcd :: _ => some ⟨.jcc .b (-51), 2⟩
  | 0x49 :: 0x83 :: 0xfc :: 0xff :: _ => some ⟨.bin .cmp .q (.reg .r12) (.imm (-1)), 4⟩
  | 0x0f :: 0x85 :: 0xf9 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .ne 249, 6⟩
  | 0x48 :: 0x83 :: 0x7b :: 0x08 :: 0x03 :: _ => some ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 8}) (.imm 3), 5⟩
  | 0x0f :: 0x83 :: 0xee :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .ae 238, 6⟩
  | 0xe8 :: 0x26 :: 0xed :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-4826)), 5⟩
  | 0x49 :: 0x89 :: 0xc5 :: _ => some ⟨.mov .q (.reg .r13) (.reg .rax), 3⟩
  | 0x49 :: 0x83 :: 0xbd :: 0xe8 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.bin .cmp .q (.mem {base := some .r13, disp := 488}) (.imm 0), 8⟩
  | 0x74 :: 0x56 :: _ => some ⟨.jcc .e 86, 2⟩
  | 0x48 :: 0x83 :: 0xfd :: 0x02 :: _ => some ⟨.bin .cmp .q (.reg .rbp) (.imm 2), 4⟩
  | 0x75 :: 0x0a :: _ => some ⟨.jcc .ne 10, 2⟩
  | 0x48 :: 0xf7 :: 0x43 :: 0x48 :: 0x08 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 8), 8⟩
  | 0x74 :: 0x46 :: _ => some ⟨.jcc .e 70, 2⟩
  | 0x48 :: 0x89 :: 0xdf :: _ => some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
  | 0x48 :: 0x8d :: 0x34 :: 0x24 :: _ => some ⟨.lea .q .rsi {base := some .rsp}, 4⟩
  | 0x48 :: 0x8d :: 0x54 :: 0x24 :: 0x08 :: _ => some ⟨.lea .q .rdx {base := some .rsp, disp := 8}, 5⟩
  | 0xe8 :: 0x68 :: 0xee :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-4504)), 5⟩
  | 0x48 :: 0x85 :: 0xc0 :: _ => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | 0x75 :: 0x07 :: _ => some ⟨.jcc .ne 7, 2⟩
  | 0xeb :: 0x07 :: _ => some ⟨.jmp (.rel 7), 2⟩
  | 0x48 :: 0xc7 :: 0xc0 :: 0xff :: 0xff :: 0xff :: 0xff :: _ => some ⟨.mov .q (.reg .rax) (.imm (-1)), 7⟩
  | 0x49 :: 0x03 :: 0x45 :: 0x40 :: _ => some ⟨.bin .add .q (.reg .rax) (.mem {base := some .r13, disp := 64}), 4⟩
  | 0x72 :: 0x06 :: _ => some ⟨.jcc .b 6, 2⟩
  | 0x48 :: 0x83 :: 0xf8 :: 0xff :: _ => some ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩
  | 0x48 :: 0xc7 :: 0xc0 :: 0xfe :: 0xff :: 0xff :: 0xff :: _ => some ⟨.mov .q (.reg .rax) (.imm (-2)), 7⟩
  | 0x4c :: 0x39 :: 0xe0 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.reg .r12), 3⟩
  | 0x49 :: 0x89 :: 0xc4 :: _ => some ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩
  | 0x0f :: 0x82 :: 0x72 :: 0xff :: 0xff :: 0xff :: _ => some ⟨.jcc .b (-142), 6⟩
  | 0x75 :: 0x58 :: _ => some ⟨.jcc .ne 88, 2⟩
  | 0x48 :: 0x83 :: 0x7b :: 0x10 :: 0x00 :: _ => some ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩
  | 0x75 :: 0x51 :: _ => some ⟨.jcc .ne 81, 2⟩
  | 0x75 :: 0x47 :: _ => some ⟨.jcc .ne 71, 2⟩
  | 0xbe :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rsi) (.imm 0), 5⟩
  | 0xe8 :: 0xfc :: 0xed :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-4612)), 5⟩
  | 0x48 :: 0x8b :: 0x4c :: 0x24 :: 0x10 :: _ => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩
  | 0x48 :: 0x03 :: 0x01 :: _ => some ⟨.bin .add .q (.reg .rax) (.mem {base := some .rcx}), 3⟩
  | 0x4c :: 0x89 :: 0xa3 :: 0x00 :: 0x09 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.mem {base := some .rbx, disp := 2304}) (.reg .r12), 7⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0x48 :: 0x83 :: 0xc4 :: 0x18 :: _ => some ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩
  | 0x41 :: 0x5d :: _ => some ⟨.pop .q (.reg .r13), 2⟩
  | 0x41 :: 0x5c :: _ => some ⟨.pop .q (.reg .r12), 2⟩
  | 0x5d :: _ => some ⟨.pop .q (.reg .rbp), 1⟩
  | 0x5b :: _ => some ⟨.pop .q (.reg .rbx), 1⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def image : List UInt8 := Artifact.image

def memoryImage (base : Val) (mem : Mem) : List UInt8 :=
  (List.range image.length).map (fun i => UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 i)))

def fetch (base : Val) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop ((s.rip - base).toNat))

def observe (instruction : Instr) (s : Cpu) : Quic.PTOPeriod.Event :=
  match instruction.op with
  | .push .q (.reg _) | .call (.rel _) => (s.rip, none, some (s.regs.rsp - 8, 8))
  | .pop .q (.reg _) => (s.rip, some (s.regs.rsp, 8), none)
  | .bin .cmp size (.mem ea) _ | .bin .test size (.mem ea) _ =>
    (s.rip, some (ea.addr s (s.rip + BitVec.ofNat 64 instruction.len), size.bytes), none)
  | _ => Quic.PTOPeriod.X86_64.observe instruction s

inductive Fetched (base : Val) : Cpu → List Quic.PTOPeriod.Event → Cpu → Prop where
  | done (s : Cpu) : Fetched base s [] s
  | next {s t : Cpu} {instruction : Instr} {trace : List Quic.PTOPeriod.Event}
      (running : s.ms = none)
      (fetchInstruction : fetch base s = some instruction)
      (remaining : Fetched base (step instruction s) trace t) :
      Fetched base s (observe instruction s :: trace) t

def instructionWidths (offsets : List Nat) : List Nat :=
  (offsets.zip (offsets.drop 1 ++ [image.length])).map fun (start, next) => next - start

def InstructionDecodeExpected : Prop :=
  (Linked.retireOffsets .linuxX86).map (fun offset => (decode (image.drop offset)).map Instr.len) =
    (instructionWidths (Linked.retireOffsets .linuxX86)).map some

end Quic.SetLossTimer.X86_64
