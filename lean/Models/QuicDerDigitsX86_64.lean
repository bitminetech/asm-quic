import X86.Semantics
import Expected.QuicDerDigitsBaseline

namespace Quic.DerDigits.X86_64
open X86
open Quic.Baseline (Address)

/-- Decoder table for the encodings reached from the local entry. -/
def encodings : List (List UInt8 × Instr) :=
  [([0x48, 0x8b, 0x36], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi}), 3⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48, 0x85, 0xf6], ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩),
   ([0x74, 0x26], ⟨.jcc .e 38, 2⟩),
   ([0x0f, 0xb6, 0x0f], ⟨.movx .zero .d .b .rcx (.mem {base := some .rdi}), 3⟩),
   ([0x48, 0x83, 0xe9, 0x30], ⟨.bin .sub .q (.reg .rcx) (.imm 48), 4⟩),
   ([0x48, 0x83, 0xf9, 0x09], ⟨.bin .cmp .q (.reg .rcx) (.imm 9), 4⟩),
   ([0x77, 0x12], ⟨.jcc .a 18, 2⟩),
   ([0x48, 0x8d, 0x04, 0x80], ⟨.lea .q .rax {base := some .rax, index := some .rax, scale := .s4}, 4⟩),
   ([0x48, 0x8d, 0x04, 0x41], ⟨.lea .q .rax {base := some .rcx, index := some .rax, scale := .s2}, 4⟩),
   ([0x48, 0x83, 0xc7, 0x01], ⟨.bin .add .q (.reg .rdi) (.imm 1), 4⟩),
   ([0x48, 0x83, 0xee, 0x01], ⟨.bin .sub .q (.reg .rsi) (.imm 1), 4⟩),
   ([0xeb, 0xdc], ⟨.jmp (.rel (-36)), 2⟩),
   ([0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff], ⟨.mov .q (.reg .rax) (.imm (-1)), 7⟩),
   ([0x48, 0x89, 0x02], ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩),
   ([0x31, 0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := encodings.flatMap Prod.fst

def offsets : List Nat := [0, 3, 5, 8, 10, 13, 17, 21, 23, 27, 31, 35, 39, 41, 48, 51, 53]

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
  | .mov .q (.reg _) (.mem ea) => ⟨s.rip, some (ea.addr s next, 8), none⟩
  | .movx .zero .d .b _ (.mem ea) => ⟨s.rip, some (ea.addr s next, 1), none⟩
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

end Quic.DerDigits.X86_64
