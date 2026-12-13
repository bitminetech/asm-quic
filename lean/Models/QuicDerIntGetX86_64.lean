import X86.Semantics
import Expected.QuicDerIntGetBaseline

namespace Quic.DerIntGet.X86_64
open X86
open Quic.Baseline (Address)

/-- Decoder table for the encodings reached from the local entry. -/
def encodings : List (List UInt8 × Instr) :=
  [([0x48, 0x83, 0x7e, 0x10, 0x08], ⟨.bin .cmp .q (.mem {base := some .rsi, disp := 16}) (.imm 8), 5⟩),
   ([0x0f, 0x82, 0xc6, 0x00, 0x00, 0x00], ⟨.jcc .b 198, 6⟩),
   ([0x48, 0x83, 0x7e, 0x18, 0x20], ⟨.bin .cmp .q (.mem {base := some .rsi, disp := 24}) (.imm 32), 5⟩),
   ([0x0f, 0x82, 0xbb, 0x00, 0x00, 0x00], ⟨.jcc .b 187, 6⟩),
   ([0x4c, 0x8b, 0x46, 0x08], ⟨.mov .q (.reg .r8) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x4c, 0x8b, 0x0e], ⟨.mov .q (.reg .r9) (.mem {base := some .rsi}), 3⟩),
   ([0x4d, 0x39, 0xc8], ⟨.bin .cmp .q (.reg .r8) (.reg .r9), 3⟩),
   ([0x0f, 0x87, 0xa1, 0x00, 0x00, 0x00], ⟨.jcc .a 161, 6⟩),
   ([0x4d, 0x29, 0xc1], ⟨.bin .sub .q (.reg .r9) (.reg .r8), 3⟩),
   ([0x49, 0x83, 0xf9, 0x03], ⟨.bin .cmp .q (.reg .r9) (.imm 3), 4⟩),
   ([0x0f, 0x82, 0x94, 0x00, 0x00, 0x00], ⟨.jcc .b 148, 6⟩),
   ([0x4c, 0x01, 0xc7], ⟨.bin .add .q (.reg .rdi) (.reg .r8), 3⟩),
   ([0x80, 0x3f, 0x02], ⟨.bin .cmp .b (.mem {base := some .rdi}) (.imm 2), 3⟩),
   ([0x0f, 0x85, 0x88, 0x00, 0x00, 0x00], ⟨.jcc .ne 136, 6⟩),
   ([0x44, 0x0f, 0xb6, 0x57, 0x01], ⟨.movx .zero .d .b .r10 (.mem {base := some .rdi, disp := 1}), 5⟩),
   ([0x4d, 0x85, 0xd2], ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩),
   ([0x74, 0x7e], ⟨.jcc .e 126, 2⟩),
   ([0x49, 0x83, 0xfa, 0x21], ⟨.bin .cmp .q (.reg .r10) (.imm 33), 4⟩),
   ([0x77, 0x78], ⟨.jcc .a 120, 2⟩),
   ([0x49, 0x83, 0xe9, 0x02], ⟨.bin .sub .q (.reg .r9) (.imm 2), 4⟩),
   ([0x4d, 0x39, 0xca], ⟨.bin .cmp .q (.reg .r10) (.reg .r9), 3⟩),
   ([0x77, 0x6f], ⟨.jcc .a 111, 2⟩),
   ([0x48, 0x83, 0xc7, 0x02], ⟨.bin .add .q (.reg .rdi) (.imm 2), 4⟩),
   ([0x44, 0x0f, 0xb6, 0x1f], ⟨.movx .zero .d .b .r11 (.mem {base := some .rdi}), 4⟩),
   ([0x49, 0x81, 0xfb, 0x80, 0x00, 0x00, 0x00], ⟨.bin .cmp .q (.reg .r11) (.imm 128), 7⟩),
   ([0x73, 0x5e], ⟨.jcc .ae 94, 2⟩),
   ([0x4d, 0x85, 0xdb], ⟨.bin .test .q (.reg .r11) (.reg .r11), 3⟩),
   ([0x75, 0x16], ⟨.jcc .ne 22, 2⟩),
   ([0x49, 0x83, 0xfa, 0x01], ⟨.bin .cmp .q (.reg .r10) (.imm 1), 4⟩),
   ([0x74, 0x53], ⟨.jcc .e 83, 2⟩),
   ([0x44, 0x0f, 0xb6, 0x5f, 0x01], ⟨.movx .zero .d .b .r11 (.mem {base := some .rdi, disp := 1}), 5⟩),
   ([0x49, 0x81, 0xfb, 0x80, 0x00, 0x00, 0x00], ⟨.bin .cmp .q (.reg .r11) (.imm 128), 7⟩),
   ([0x72, 0x45], ⟨.jcc .b 69, 2⟩),
   ([0xeb, 0x06], ⟨.jmp (.rel 6), 2⟩),
   ([0x49, 0x83, 0xfa, 0x20], ⟨.bin .cmp .q (.reg .r10) (.imm 32), 4⟩),
   ([0x77, 0x3d], ⟨.jcc .a 61, 2⟩),
   ([0x4b, 0x8d, 0x44, 0x10, 0x02], ⟨.lea .q .rax {base := some .r8, index := some .r10, disp := 2}, 5⟩),
   ([0x48, 0x89, 0x02], ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩),
   ([0x49, 0x83, 0xfa, 0x21], ⟨.bin .cmp .q (.reg .r10) (.imm 33), 4⟩),
   ([0x75, 0x06], ⟨.jcc .ne 6, 2⟩),
   ([0x48, 0xff, 0xc7], ⟨.un .inc .q (.reg .rdi), 3⟩),
   ([0x49, 0xff, 0xca], ⟨.un .dec .q (.reg .r10), 3⟩),
   ([0x41, 0xb9, 0x20, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .r9) (.imm 32), 6⟩),
   ([0x4d, 0x29, 0xd1], ⟨.bin .sub .q (.reg .r9) (.reg .r10), 3⟩),
   ([0x74, 0x0b], ⟨.jcc .e 11, 2⟩),
   ([0xc6, 0x01, 0x00], ⟨.mov .b (.mem {base := some .rcx}) (.imm 0), 3⟩),
   ([0x48, 0xff, 0xc1], ⟨.un .inc .q (.reg .rcx), 3⟩),
   ([0x49, 0xff, 0xc9], ⟨.un .dec .q (.reg .r9), 3⟩),
   ([0x75, 0xf5], ⟨.jcc .ne (-11), 2⟩),
   ([0x0f, 0xb6, 0x07], ⟨.movx .zero .d .b .rax (.mem {base := some .rdi}), 3⟩),
   ([0x88, 0x01], ⟨.mov .b (.mem {base := some .rcx}) (.reg .rax), 2⟩),
   ([0x48, 0xff, 0xc7], ⟨.un .inc .q (.reg .rdi), 3⟩),
   ([0x48, 0xff, 0xc1], ⟨.un .inc .q (.reg .rcx), 3⟩),
   ([0x49, 0xff, 0xca], ⟨.un .dec .q (.reg .r10), 3⟩),
   ([0x75, 0xf0], ⟨.jcc .ne (-16), 2⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩),
   ([0x48, 0xc7, 0x02, 0x00, 0x00, 0x00, 0x00], ⟨.mov .q (.mem {base := some .rdx}) (.imm 0), 7⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩),
   ([0xb8, 0x01, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := encodings.flatMap Prod.fst

def offsets : List Nat := [0, 5, 11, 16, 22, 26, 29, 32, 38, 41, 45, 51, 54, 57, 63, 68, 71, 73, 77, 79, 83, 86, 88, 92, 96, 103, 105, 108, 110, 114, 116, 121, 128, 130, 132, 136, 138, 143, 146, 150, 152, 155, 158, 164, 167, 169, 172, 175, 178, 180, 183, 185, 188, 191, 194, 196, 198, 199, 206, 208, 209, 214]

def ordinary (base : Address) : List Address := offsets.map (address base)

def decode (bytes : List UInt8) : Option Instr :=
  (encodings.find? (fun row => row.1 == bytes)).map Prod.snd

def width (offset : Nat) : Nat :=
  match offsets.idxOf offset with
  | i => ((encodings[i]?).map (fun row => row.1.length)).getD 0

def HasImage (base : Address) (m : Mem) : Prop :=
  ∀ i, i < image.length → m.read (address base i) = image[i]!.toBitVec

def fetch (base : Address) (s : Cpu) : Option Instr :=
  let bytes := width (s.rip - base).toNat
  decode ((List.range bytes).map (fun i => UInt8.ofBitVec (s.mem.read (address s.rip i))))

def observe (inst : Instr) (s : Cpu) : Access :=
  let next := address s.rip inst.len
  match inst.op with
  | .movx .zero .d .b _ (.mem ea) => ⟨s.rip, some (ea.addr s next, 1), none⟩
  | .mov .b (.mem ea) _ => ⟨s.rip, none, some (ea.addr s next, 1)⟩
  | .bin .cmp .q (.mem ea) _ | .mov .q (.reg _) (.mem ea) =>
      ⟨s.rip, some (ea.addr s next, 8), none⟩
  | .bin .cmp .b (.mem ea) _ => ⟨s.rip, some (ea.addr s next, 1), none⟩
  | .mov .q (.mem ea) _ => ⟨s.rip, none, some (ea.addr s next, 8)⟩
  | .ret => ⟨s.rip, some (s.regs.rsp, 8), none⟩
  | _ => ⟨s.rip, none, none⟩

inductive Executes (base : Address) : List Access → Cpu → Cpu → Prop where
  | stop (s : Cpu) : Executes base [] s s
  | next {events : List Access} {s t : Cpu} {inst : Instr}
      (live : s.ms = none) (fetched : fetch base s = some inst)
      (tail : Executes base events (step inst s) t) :
      Executes base (observe inst s :: events) s t

def inst (i : Fin encodings.length) : Instr := encodings[i.val].2

end Quic.DerIntGet.X86_64
