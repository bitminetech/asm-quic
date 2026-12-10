import X86.Semantics
import Requirements.QuicRd8

namespace Quic.Rd8.X86_64

open X86

def checkAvailable : Instr := ⟨.bin .cmp .q (.mem { base := some .rsi }) (.imm 1), 4⟩
def skipShort : Instr := ⟨.jcc .b 9, 2⟩
def loadFirst : Instr :=
  ⟨.movx .zero .d .b .rax (.mem { base := some .rdi }), 3⟩

def storeOutput : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩
def clearStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def shortStatus : Instr := ⟨.mov .d (.reg .rax) (.imm 2), 5⟩
def returnInstruction : Instr := ⟨.ret, 1⟩

def bytes : List UInt8 :=
  [0x48, 0x83, 0x3e, 0x01, 0x72, 0x09, 0x0f, 0xb6, 0x07, 0x48, 0x89, 0x02,
   0x31, 0xc0, 0xc3, 0xb8, 0x02, 0x00, 0x00, 0x00, 0xc3]

/-- Scoped decoder for the exact encodings used by this symbol. -/
def decode : List UInt8 → Option Instr
  | 0x48 :: 0x83 :: 0x3e :: 0x01 :: _ => some checkAvailable
  | 0x72 :: 0x09 :: _ => some skipShort
  | 0x0f :: 0xb6 :: 0x07 :: _ => some loadFirst
  | 0x48 :: 0x89 :: 0x02 :: _ => some storeOutput
  | 0x31 :: 0xc0 :: _ => some clearStatus
  | 0xb8 :: 0x02 :: 0x00 :: 0x00 :: 0x00 :: _ => some shortStatus
  | 0xc3 :: _ => some returnInstruction
  | _ => none

def memoryImage (base : Word) (m : Mem) : List UInt8 :=
  (List.range bytes.length).map fun i => UInt8.ofBitVec (m.read (relativeAddress base i))

def fetch (base : Word) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop (s.rip - base).toNat)

def observe (s : Cpu) (i : Instr) : TraceEvent :=
  let next := s.rip + BitVec.ofNat 64 i.len
  (s.rip,
    match i.op with
    | .mov .q _ (.mem a) | .bin .cmp .q (.mem a) _ => some (a.addr s next, 8)
    | .movx .zero .d .b _ (.mem a) => some (a.addr s next, 1)
    | .ret => some (s.regs.rsp, 8)
    | _ => none,
    match i.op with
    | .mov .q (.mem a) _ => some (a.addr s next, 8)
    | _ => none)

inductive Fetched (base : Word) : Cpu → List TraceEvent → Cpu → Prop where
  | done (s : Cpu) : Fetched base s [] s
  | next {s u : Cpu} {i : Instr} {trace : List TraceEvent}
      (running : s.ms = none) (instruction : fetch base s = some i)
      (remaining : Fetched base (step i s) trace u) :
      Fetched base s (observe s i :: trace) u

end Quic.Rd8.X86_64
