import X86.Semantics
import Requirements.QuicRd24

namespace Quic.Rd24.X86_64

open X86

def checkAvailable : Instr := ⟨.bin .cmp .q (.mem { base := some .rsi }) (.imm 3), 4⟩
def skipShort : Instr := ⟨.jcc .b 27, 2⟩
def loadFirst : Instr :=
  ⟨.movx .zero .d .b .rax (.mem { base := some .rdi }), 3⟩

def shiftFirst : Instr := ⟨.shift .shl .d (.reg .rax) (.imm8 16), 3⟩

def loadSecond : Instr :=
  ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi, disp := 1 }), 4⟩

def shiftSecond : Instr := ⟨.shift .shl .d (.reg .rcx) (.imm8 8), 3⟩

def combineFirst : Instr := ⟨.bin .or .d (.reg .rax) (.reg .rcx), 2⟩

def loadThird : Instr :=
  ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi, disp := 2 }), 4⟩

def storeOutput : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩
def clearStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def shortStatus : Instr := ⟨.mov .d (.reg .rax) (.imm 2), 5⟩
def returnInstruction : Instr := ⟨.ret, 1⟩

def bytes : List UInt8 :=
  [0x48, 0x83, 0x3e, 0x03, 0x72, 0x1b, 0x0f, 0xb6, 0x07, 0xc1, 0xe0, 0x10,
   0x0f, 0xb6, 0x4f, 0x01, 0xc1, 0xe1, 0x08, 0x09, 0xc8, 0x0f, 0xb6, 0x4f, 0x02,
   0x09, 0xc8, 0x48, 0x89, 0x02, 0x31, 0xc0, 0xc3, 0xb8, 0x02, 0x00, 0x00, 0x00, 0xc3]

/-- Scoped decoder for the exact encodings used by this symbol. -/
def decode : List UInt8 → Option Instr
  | 0x48 :: 0x83 :: 0x3e :: 0x03 :: _ => some checkAvailable
  | 0x72 :: 0x1b :: _ => some skipShort
  | 0x0f :: 0xb6 :: 0x07 :: _ => some loadFirst
  | 0xc1 :: 0xe0 :: 0x10 :: _ => some shiftFirst
  | 0x0f :: 0xb6 :: 0x4f :: 0x01 :: _ => some loadSecond
  | 0xc1 :: 0xe1 :: 0x08 :: _ => some shiftSecond
  | 0x09 :: 0xc8 :: _ => some combineFirst
  | 0x0f :: 0xb6 :: 0x4f :: 0x02 :: _ => some loadThird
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

end Quic.Rd24.X86_64
