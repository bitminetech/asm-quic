import X86.Semantics
import Requirements.QuicCCLost

namespace Quic.CCLost.X86_64

open X86

def loadSent : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rsi }), 3⟩
def checkRecovery : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem { base := some .rdi, disp := 0x8c8 }), 7⟩
def skipEpoch : Instr := ⟨.jcc .be 47, 2⟩
def loadNow : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdx }), 3⟩
def saveRecovery : Instr := ⟨.mov .q (.mem { base := some .rdi, disp := 0x8c8 }) (.reg .rax), 7⟩
def loadWindow : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 0x8b8 }), 7⟩
def halveWindow : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 1), 3⟩
def saveThreshold : Instr := ⟨.mov .q (.mem { base := some .rdi, disp := 0x8c0 }) (.reg .rax), 7⟩
def checkMinimum : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm 2400), 6⟩
def skipClamp : Instr := ⟨.jcc .ae 5, 2⟩
def clampWindow : Instr := ⟨.mov .d (.reg .rax) (.imm 2400), 5⟩
def saveWindow : Instr := ⟨.mov .q (.mem { base := some .rdi, disp := 0x8b8 }) (.reg .rax), 7⟩
def clearStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def returnInstruction : Instr := ⟨.ret, 1⟩

def bytes : List UInt8 :=
  [0x48,0x8b,0x06, 0x48,0x3b,0x87,0xc8,0x08,0x00,0x00, 0x76,0x2f, 0x48,0x8b,0x02,
   0x48,0x89,0x87,0xc8,0x08,0x00,0x00, 0x48,0x8b,0x87,0xb8,0x08,0x00,0x00,
   0x48,0xd1,0xe8, 0x48,0x89,0x87,0xc0,0x08,0x00,0x00, 0x48,0x3d,0x60,0x09,0x00,0x00,
   0x73,0x05, 0xb8,0x60,0x09,0x00,0x00, 0x48,0x89,0x87,0xb8,0x08,0x00,0x00, 0x31,0xc0, 0xc3]

/-- A scoped decoder for the exact linked byte sequences. Width, register,
addressing, branch displacement and length are fixed at each site. -/
def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x06 :: _ => some loadSent
  | 0x48 :: 0x3b :: 0x87 :: 0xc8 :: 0x08 :: 0x00 :: 0x00 :: _ => some checkRecovery
  | 0x76 :: 0x2f :: _ => some skipEpoch
  | 0x48 :: 0x8b :: 0x02 :: _ => some loadNow
  | 0x48 :: 0x89 :: 0x87 :: 0xc8 :: 0x08 :: 0x00 :: 0x00 :: _ => some saveRecovery
  | 0x48 :: 0x8b :: 0x87 :: 0xb8 :: 0x08 :: 0x00 :: 0x00 :: _ => some loadWindow
  | 0x48 :: 0xd1 :: 0xe8 :: _ => some halveWindow
  | 0x48 :: 0x89 :: 0x87 :: 0xc0 :: 0x08 :: 0x00 :: 0x00 :: _ => some saveThreshold
  | 0x48 :: 0x3d :: 0x60 :: 0x09 :: 0x00 :: 0x00 :: _ => some checkMinimum
  | 0x73 :: 0x05 :: _ => some skipClamp
  | 0xb8 :: 0x60 :: 0x09 :: 0x00 :: 0x00 :: _ => some clampWindow
  | 0x48 :: 0x89 :: 0x87 :: 0xb8 :: 0x08 :: 0x00 :: 0x00 :: _ => some saveWindow
  | 0x31 :: 0xc0 :: _ => some clearStatus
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
    | .mov .q _ (.mem a) | .bin .cmp .q _ (.mem a) => some (a.addr s next, 8)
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

end Quic.CCLost.X86_64
