import X86.Semantics

namespace Quic.RecordAt.X86_64

open X86

def loadHead : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 0x8a0 }), 7⟩
def addIndex : Instr := ⟨.bin .add .q (.reg .rax) (.mem { base := some .rsi }), 3⟩
def copySum : Instr := ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩
def subtractCapacity : Instr := ⟨.bin .sub .q (.reg .rcx) (.mem { base := some .rdi, disp := 0x898 }), 7⟩
def selectWrapped : Instr := ⟨.cmov .ae .q .rax (.reg .rcx), 4⟩
def scaleSlot : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 7), 4⟩
def addBase : Instr := ⟨.bin .add .q (.reg .rax) (.mem { base := some .rdi, disp := 0x890 }), 7⟩
def storeOutput : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩
def clearStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def returnInstruction : Instr := ⟨.ret, 1⟩

def instructions : List Instr :=
  [loadHead, addIndex, copySum, subtractCapacity, selectWrapped, scaleSlot, addBase, storeOutput, clearStatus, returnInstruction]

def byteImage : List UInt8 :=
  [0x48, 0x8b, 0x87, 0xa0, 0x08, 0x00, 0x00,
   0x48, 0x03, 0x06,
   0x48, 0x89, 0xc1,
   0x48, 0x2b, 0x8f, 0x98, 0x08, 0x00, 0x00,
   0x48, 0x0f, 0x43, 0xc1,
   0x48, 0xc1, 0xe0, 0x07,
   0x48, 0x03, 0x87, 0x90, 0x08, 0x00, 0x00,
   0x48, 0x89, 0x02,
   0x31, 0xc0,
   0xc3]

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x87 :: 0xa0 :: 0x08 :: 0x00 :: 0x00 :: _ => some loadHead
  | 0x48 :: 0x03 :: 0x06 :: _ => some addIndex
  | 0x48 :: 0x89 :: 0xc1 :: _ => some copySum
  | 0x48 :: 0x2b :: 0x8f :: 0x98 :: 0x08 :: 0x00 :: 0x00 :: _ => some subtractCapacity
  | 0x48 :: 0x0f :: 0x43 :: 0xc1 :: _ => some selectWrapped
  | 0x48 :: 0xc1 :: 0xe0 :: 0x07 :: _ => some scaleSlot
  | 0x48 :: 0x03 :: 0x87 :: 0x90 :: 0x08 :: 0x00 :: 0x00 :: _ => some addBase
  | 0x48 :: 0x89 :: 0x02 :: _ => some storeOutput
  | 0x31 :: 0xc0 :: _ => some clearStatus
  | 0xc3 :: _ => some returnInstruction
  | _ => none

def offsets : List Nat := [0, 7, 10, 13, 20, 24, 28, 35, 38, 40]
def memoryImage (base : Val) (memory : Mem) : List UInt8 :=
  (List.range byteImage.length).map (fun i => UInt8.ofBitVec (memory.read (base + BitVec.ofNat 64 i)))
def fetch (base : Val) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop ((s.rip - base).toNat))
def executePrefix (n : Nat) (s : Cpu) : Cpu :=
  (instructions.take n).foldl (fun state instruction => step instruction state) s
def call (s : Cpu) : Cpu := executePrefix 10 s
def runFetched (base : Val) (s : Cpu) : Nat → Option Cpu
  | 0 => some s
  | n + 1 => do
      let state ← runFetched base s n
      let instruction ← fetch base state
      pure (step instruction state)
def nonvolatile (s : Cpu) :=
  (s.regs.rbx, s.regs.rbp, s.regs.r12, s.regs.r13, s.regs.r14, s.regs.r15)
def ambient (s : Cpu) := (s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx, s.flags.df)

abbrev TraceEvent := Val × Option (Val × Nat) × Option (Val × Nat)
def observe (i : Instr) (s : Cpu) : TraceEvent :=
  let next := s.rip + BitVec.ofNat 64 i.len
  (s.rip,
    match i.op with
    | .mov _ _ (.mem ea) => some (ea.addr s next, 8)
    | .bin _ width _ (.mem ea) => some (ea.addr s next, width.bytes)
    | .ret => some (s.regs.rsp, 8)
    | _ => none,
    match i.op with
    | .mov width (.mem ea) _ => some (ea.addr s next, width.bytes)
    | _ => none)
def modeledTrace (s : Cpu) : List TraceEvent :=
  (List.range 10).map (fun n => observe instructions[n]! (executePrefix n s))

end Quic.RecordAt.X86_64
