import X86.Semantics

namespace Quic.Get24.X86_64

open X86

def loadFirst : Instr :=
  ⟨.movx .zero .d .b .rax (.mem { base := some .rdi }), 3⟩

def shiftFirst : Instr := ⟨.shift .shl .d (.reg .rax) (.imm8 16), 3⟩

def loadSecond : Instr :=
  ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi, disp := 1 }), 4⟩

def shiftSecond : Instr := ⟨.shift .shl .d (.reg .rcx) (.imm8 8), 3⟩

def combineFirst : Instr := ⟨.bin .or .d (.reg .rax) (.reg .rcx), 2⟩

def protectedState (s : Cpu) := (s.ms, s.mem, s.regs.rdi, s.regs.rsi, s.regs.rsp)

def loadThird : Instr :=
  ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi, disp := 2 }), 4⟩

def firstFive (s : Cpu) : Cpu :=
  step combineFirst (step shiftSecond (step loadSecond (step shiftFirst (step loadFirst s))))

def firstSeven (s : Cpu) : Cpu := step combineFirst (step loadThird (firstFive s))

def storeOutput : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩

def clearStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

def returnInstruction : Instr := ⟨.ret, 1⟩

def callAfterStore (s : Cpu) : Cpu := step storeOutput (firstSeven s)

def callBeforeReturn (s : Cpu) : Cpu := step clearStatus (callAfterStore s)

def call (s : Cpu) : Cpu := step returnInstruction (callBeforeReturn s)

def decode : List UInt8 → Option Instr
  | 0x0f :: 0xb6 :: 0x07 :: _ => some loadFirst
  | 0xc1 :: 0xe0 :: 0x10 :: _ => some shiftFirst
  | 0x0f :: 0xb6 :: 0x4f :: 0x01 :: _ => some loadSecond
  | 0xc1 :: 0xe1 :: 0x08 :: _ => some shiftSecond
  | 0x09 :: 0xc8 :: _ => some combineFirst
  | 0x0f :: 0xb6 :: 0x4f :: 0x02 :: _ => some loadThird
  | 0x48 :: 0x89 :: 0x06 :: _ => some storeOutput
  | 0x31 :: 0xc0 :: _ => some clearStatus
  | 0xc3 :: _ => some returnInstruction
  | _ => none

def byteImage : List UInt8 :=
  [0x0f, 0xb6, 0x07, 0xc1, 0xe0, 0x10, 0x0f, 0xb6, 0x4f, 0x01,
   0xc1, 0xe1, 0x08, 0x09, 0xc8, 0x0f, 0xb6, 0x4f, 0x02, 0x09,
   0xc8, 0x48, 0x89, 0x06, 0x31, 0xc0, 0xc3]

def instructionOffsets : List Nat := [0, 3, 6, 10, 13, 15, 19, 21, 24, 26]

def instructions : List Instr :=
  [loadFirst, shiftFirst, loadSecond, shiftSecond, combineFirst, loadThird,
    combineFirst, storeOutput, clearStatus, returnInstruction]

def nonvolatile (s : Cpu) :=
  (s.regs.rbx, s.regs.rbp, s.regs.r12, s.regs.r13, s.regs.r14, s.regs.r15)

/-- Modeled non-integer machine state and the direction flag. -/
def ambient (s : Cpu) := (s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx, s.flags.df)

def memoryImage (base : Val) (memory : Mem) : List UInt8 :=
  (List.range byteImage.length).map (fun i =>
    UInt8.ofBitVec (memory.read (base + BitVec.ofNat 64 i)))

def fetch (base : Val) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop ((s.rip - base).toNat))

def executePrefix (n : Nat) (s : Cpu) : Cpu :=
  (instructions.take n).foldl (fun state instruction => step instruction state) s

def runFetched (base : Val) (s : Cpu) : Nat → Option Cpu
  | 0 => some s
  | n + 1 => do
      let state ← runFetched base s n
      let instruction ← fetch base state
      pure (step instruction state)

end Quic.Get24.X86_64
