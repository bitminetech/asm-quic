import X86.Semantics
import Expected.QuicSigalgsOkBaseline

namespace Quic.SigalgsOk.X86_64
open X86
open Quic.Baseline (Address)

/-- Decoder table for the encodings reached from the local entry. -/
def encodings : List (List UInt8 × Instr) :=
  [([0x4c, 0x8b, 0x06], ⟨.mov .q (.reg .r8) (.mem { base := some .rsi }), 3⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x49, 0x83, 0xf8, 0x04], ⟨.bin .cmp .q (.reg .r8) (.imm 4), 4⟩),
   ([0x72, 0x49], ⟨.jcc .b 73, 2⟩),
   ([0x49, 0x81, 0xf8, 0xff, 0xff, 0x00, 0x00], ⟨.bin .cmp .q (.reg .r8) (.imm 65535), 7⟩),
   ([0x77, 0x40], ⟨.jcc .a 64, 2⟩),
   ([0x49, 0xf7, 0xc0, 0x01, 0x00, 0x00, 0x00], ⟨.bin .test .q (.reg .r8) (.imm 1), 7⟩),
   ([0x75, 0x37], ⟨.jcc .ne 55, 2⟩),
   ([0x0f, 0xb6, 0x0f], ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi }), 3⟩),
   ([0x0f, 0xb6, 0x77, 0x01], ⟨.movx .zero .d .b .rsi (.mem { base := some .rdi, disp := 1 }), 4⟩),
   ([0xc1, 0xe1, 0x08], ⟨.shift .shl .d (.reg .rcx) (.imm8 8), 3⟩),
   ([0x09, 0xf1], ⟨.bin .or .d (.reg .rcx) (.reg .rsi), 2⟩),
   ([0x49, 0x83, 0xe8, 0x02], ⟨.bin .sub .q (.reg .r8) (.imm 2), 4⟩),
   ([0x4c, 0x39, 0xc1], ⟨.bin .cmp .q (.reg .rcx) (.reg .r8), 3⟩),
   ([0x75, 0x22], ⟨.jcc .ne 34, 2⟩),
   ([0x48, 0x83, 0xc7, 0x02], ⟨.bin .add .q (.reg .rdi) (.imm 2), 4⟩),
   ([0x0f, 0xb6, 0x0f], ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi }), 3⟩),
   ([0x0f, 0xb6, 0x77, 0x01], ⟨.movx .zero .d .b .rsi (.mem { base := some .rdi, disp := 1 }), 4⟩),
   ([0x83, 0xf9, 0x04], ⟨.bin .cmp .d (.reg .rcx) (.imm 4), 3⟩),
   ([0x75, 0x05], ⟨.jcc .ne 5, 2⟩),
   ([0x83, 0xfe, 0x03], ⟨.bin .cmp .d (.reg .rsi) (.imm 3), 3⟩),
   ([0x74, 0x08], ⟨.jcc .e 8, 2⟩),
   ([0x49, 0x83, 0xe8, 0x02], ⟨.bin .sub .q (.reg .r8) (.imm 2), 4⟩),
   ([0x75, 0xe5], ⟨.jcc .ne (-27), 2⟩),
   ([0xeb, 0x05], ⟨.jmp (.rel 5), 2⟩),
   ([0xb8, 0x01, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
   ([0x48, 0x89, 0x02], ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := encodings.flatMap Prod.fst

def offsets : List Nat := [0, 3, 5, 9, 11, 18, 20, 27, 29, 32, 36, 39, 41, 45, 48, 50, 54, 57, 61, 64, 66, 69, 71, 75, 77, 79, 84, 87, 89]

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
  | .mov .q _ (.mem ea) | .bin .cmp .q _ (.mem ea) => ⟨s.rip, inst.len, some (ea.addr s next, 8), none⟩
  | .movx .zero .d .b _ (.mem ea) => ⟨s.rip, inst.len, some (ea.addr s next, 1), none⟩
  | .mov .q (.mem ea) _ => ⟨s.rip, inst.len, none, some (ea.addr s next, 8)⟩
  | .ret => ⟨s.rip, inst.len, some (s.regs.rsp, 8), none⟩
  | _ => ⟨s.rip, inst.len, none, none⟩

inductive Executes (base : Address) : List Access → Cpu → Cpu → Prop where
  | stop (s : Cpu) : Executes base [] s s
  | next {events : List Access} {s t : Cpu} {inst : Instr}
      (live : s.ms = none) (fetched : fetch base s = some inst)
      (tail : Executes base events (step inst s) t) :
      Executes base (observe inst s :: events) s t

def inst (i : Fin encodings.length) : Instr := encodings[i.val].2

end Quic.SigalgsOk.X86_64
