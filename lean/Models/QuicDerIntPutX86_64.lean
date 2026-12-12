import X86.Semantics
import Expected.QuicDerIntPutBaseline

namespace Quic.DerIntPut.X86_64
open X86
open Quic.Baseline (Address)

/-- Decoder table for the encodings reached from the local entry. -/
def encodings : List (List UInt8 × Instr) :=
  [([0xb9, 0x20, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rcx) (.imm 32), 5⟩),
   ([0x0f, 0xb6, 0x07], ⟨.movx .zero .d .b .rax (.mem {base := some .rdi}), 3⟩),
   ([0x83, 0xf9, 0x01], ⟨.bin .cmp .d (.reg .rcx) (.imm 1), 3⟩),
   ([0x74, 0x0d], ⟨.jcc .e 13, 2⟩),
   ([0x85, 0xc0], ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x75, 0x09], ⟨.jcc .ne 9, 2⟩),
   ([0x48, 0x83, 0xc7, 0x01], ⟨.bin .add .q (.reg .rdi) (.imm 1), 4⟩),
   ([0x83, 0xe9, 0x01], ⟨.bin .sub .d (.reg .rcx) (.imm 1), 3⟩),
   ([0xeb, 0xeb], ⟨.jmp (.rel (-21)), 2⟩),
   ([0x41, 0xb8, 0x02, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .r8) (.imm 2), 6⟩),
   ([0x44, 0x88, 0x06], ⟨.mov .b (.mem {base := some .rsi}) (.reg .r8), 3⟩),
   ([0x41, 0x89, 0xc8], ⟨.mov .d (.reg .r8) (.reg .rcx), 3⟩),
   ([0x49, 0x89, 0xf1], ⟨.mov .q (.reg .r9) (.reg .rsi), 3⟩),
   ([0x48, 0x83, 0xc6, 0x02], ⟨.bin .add .q (.reg .rsi) (.imm 2), 4⟩),
   ([0x3d, 0x80, 0x00, 0x00, 0x00], ⟨.bin .cmp .d (.reg .rax) (.imm 128), 5⟩),
   ([0x72, 0x0b], ⟨.jcc .b 11, 2⟩),
   ([0xc6, 0x06, 0x00], ⟨.mov .b (.mem {base := some .rsi}) (.imm 0), 3⟩),
   ([0x48, 0x83, 0xc6, 0x01], ⟨.bin .add .q (.reg .rsi) (.imm 1), 4⟩),
   ([0x41, 0x83, 0xc0, 0x01], ⟨.bin .add .d (.reg .r8) (.imm 1), 4⟩),
   ([0x45, 0x88, 0x41, 0x01], ⟨.mov .b (.mem {base := some .r9, disp := 1}) (.reg .r8), 4⟩),
   ([0x49, 0x83, 0xc0, 0x02], ⟨.bin .add .q (.reg .r8) (.imm 2), 4⟩),
   ([0x4c, 0x89, 0x02], ⟨.mov .q (.mem {base := some .rdx}) (.reg .r8), 3⟩),
   ([0x0f, 0xb6, 0x07], ⟨.movx .zero .d .b .rax (.mem {base := some .rdi}), 3⟩),
   ([0x88, 0x06], ⟨.mov .b (.mem {base := some .rsi}) (.reg .rax), 2⟩),
   ([0x48, 0x83, 0xc7, 0x01], ⟨.bin .add .q (.reg .rdi) (.imm 1), 4⟩),
   ([0x48, 0x83, 0xc6, 0x01], ⟨.bin .add .q (.reg .rsi) (.imm 1), 4⟩),
   ([0x83, 0xe9, 0x01], ⟨.bin .sub .d (.reg .rcx) (.imm 1), 3⟩),
   ([0x75, 0xee], ⟨.jcc .ne (-18), 2⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := encodings.flatMap Prod.fst

def offsets : List Nat := [0, 5, 8, 11, 13, 15, 17, 21, 24, 26, 32, 35, 38, 41, 45, 50, 52, 55, 59, 63, 67, 71, 74, 77, 79, 83, 87, 90, 92, 94]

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
  | .mov .q (.mem ea) (.reg _) => ⟨s.rip, none, some (ea.addr s next, 8)⟩
  | .ret => ⟨s.rip, some (s.regs.rsp, 8), none⟩
  | _ => ⟨s.rip, none, none⟩

inductive Executes (base : Address) : List Access → Cpu → Cpu → Prop where
  | stop (s : Cpu) : Executes base [] s s
  | next {events : List Access} {s t : Cpu} {inst : Instr}
      (live : s.ms = none) (fetched : fetch base s = some inst)
      (tail : Executes base events (step inst s) t) :
      Executes base (observe inst s :: events) s t

def inst (i : Fin encodings.length) : Instr := encodings[i.val].2

end Quic.DerIntPut.X86_64
