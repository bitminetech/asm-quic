import X86.Semantics
import Expected.QuicPbKeyBaseline

namespace Quic.PbKey.X86_64
open X86
open Quic.Baseline (Address)

/-- Decoder table for the encodings reached from the local entry. -/
def encodings : List (List UInt8 × Instr) :=
  [([0x48, 0x8b, 0x36], ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩),
   ([0x48, 0x83, 0xfe, 0x04], ⟨.bin .cmp .q (.reg .rsi) (.imm 4), 4⟩),
   ([0x72, 0x46], ⟨.jcc .b 70, 2⟩),
   ([0x0f, 0xb6, 0x07], ⟨.movx .zero .d .b .rax (.mem { base := some .rdi }), 3⟩),
   ([0x83, 0xf8, 0x08], ⟨.bin .cmp .d (.reg .rax) (.imm 8), 3⟩),
   ([0x75, 0x3e], ⟨.jcc .ne 62, 2⟩),
   ([0x0f, 0xb6, 0x4f, 0x01], ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi, disp := 1 }), 4⟩),
   ([0x81, 0xf9, 0x80, 0x00, 0x00, 0x00], ⟨.bin .cmp .d (.reg .rcx) (.imm 128), 6⟩),
   ([0x73, 0x32], ⟨.jcc .ae 50, 2⟩),
   ([0x0f, 0xb6, 0x47, 0x02], ⟨.movx .zero .d .b .rax (.mem { base := some .rdi, disp := 2 }), 4⟩),
   ([0x83, 0xf8, 0x12], ⟨.bin .cmp .d (.reg .rax) (.imm 18), 3⟩),
   ([0x75, 0x29], ⟨.jcc .ne 41, 2⟩),
   ([0x44, 0x0f, 0xb6, 0x47, 0x03], ⟨.movx .zero .d .b .r8 (.mem { base := some .rdi, disp := 3 }), 5⟩),
   ([0x41, 0x81, 0xf8, 0x80, 0x00, 0x00, 0x00], ⟨.bin .cmp .d (.reg .r8) (.imm 128), 7⟩),
   ([0x73, 0x1b], ⟨.jcc .ae 27, 2⟩),
   ([0x48, 0x83, 0xee, 0x04], ⟨.bin .sub .q (.reg .rsi) (.imm 4), 4⟩),
   ([0x4c, 0x39, 0xc6], ⟨.bin .cmp .q (.reg .rsi) (.reg .r8), 3⟩),
   ([0x75, 0x12], ⟨.jcc .ne 18, 2⟩),
   ([0x48, 0x89, 0x0a], ⟨.mov .q (.mem { base := some .rdx }) (.reg .rcx), 3⟩),
   ([0x48, 0xc7, 0x42, 0x08, 0x04, 0x00, 0x00, 0x00], ⟨.mov .q (.mem { base := some .rdx, disp := 8 }) (.imm 4), 8⟩),
   ([0x4c, 0x89, 0x42, 0x10], ⟨.mov .q (.mem { base := some .rdx, disp := 16 }) (.reg .r8), 4⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩),
   ([0xb8, 0x02, 0x00, 0x00, 0x00], ⟨.mov .d (.reg .rax) (.imm 2), 5⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := encodings.flatMap Prod.fst

def offsets : List Nat := [0, 3, 7, 9, 12, 15, 17, 21, 27, 29, 33, 36, 38, 43, 50, 52, 56, 59, 61, 64, 72, 76, 78, 79, 84]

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
  | .mov .q _ (.mem ea) | .bin .cmp .q _ (.mem ea) => ⟨s.rip, some (ea.addr s next, 8), none⟩
  | .movx .zero .d .b _ (.mem ea) => ⟨s.rip, some (ea.addr s next, 1), none⟩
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

end Quic.PbKey.X86_64
