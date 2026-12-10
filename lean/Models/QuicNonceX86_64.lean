import X86.Semantics

namespace Quic.Nonce.X86_64
open X86

def loadLowIV : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := 16 }), 4⟩
def loadHighIV : Instr := ⟨.mov .d (.reg .rcx) (.mem { base := some .rdi, disp := 24 }), 3⟩
def loadNumber : Instr := ⟨.mov .q (.reg .r8) (.mem { base := some .rsi }), 3⟩
def reverseNumber : Instr := ⟨.bswap .q .r8, 3⟩
def copyNumber : Instr := ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩
def shiftLeft : Instr := ⟨.shift .shl .q (.reg .r9) (.imm8 32), 4⟩
def xorLowIV : Instr := ⟨.bin .xor .q (.reg .rax) (.reg .r9), 3⟩
def shiftRight : Instr := ⟨.shift .shr .q (.reg .r8) (.imm8 32), 4⟩
def xorHighIV : Instr := ⟨.bin .xor .d (.reg .rcx) (.reg .r8), 3⟩
def storeLow : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩
def storeHigh : Instr := ⟨.mov .d (.mem { base := some .rdx, disp := 8 }) (.reg .rcx), 3⟩
def storePadding : Instr := ⟨.mov .d (.mem { base := some .rdx, disp := 12 }) (.imm 0), 7⟩
def clearStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def returnInstruction : Instr := ⟨.ret, 1⟩

def byteImage : List UInt8 :=
  [0x48, 0x8b, 0x47, 0x10,
   0x8b, 0x4f, 0x18,
   0x4c, 0x8b, 0x06,
   0x49, 0x0f, 0xc8,
   0x4d, 0x89, 0xc1,
   0x49, 0xc1, 0xe1, 0x20,
   0x4c, 0x31, 0xc8,
   0x49, 0xc1, 0xe8, 0x20,
   0x44, 0x31, 0xc1,
   0x48, 0x89, 0x02,
   0x89, 0x4a, 0x08,
   0xc7, 0x42, 0x0c, 0x00, 0x00, 0x00, 0x00,
   0x31, 0xc0,
   0xc3]

def instructions : List Instr :=
  [loadLowIV, loadHighIV, loadNumber, reverseNumber, copyNumber, shiftLeft, xorLowIV,
   shiftRight, xorHighIV, storeLow, storeHigh, storePadding, clearStatus, returnInstruction]

def offsets : List Nat := [0, 4, 7, 10, 13, 16, 20, 23, 27, 30, 33, 36, 43, 45]

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x47 :: 0x10 :: _ => some loadLowIV
  | 0x8b :: 0x4f :: 0x18 :: _ => some loadHighIV
  | 0x4c :: 0x8b :: 0x06 :: _ => some loadNumber
  | 0x49 :: 0x0f :: 0xc8 :: _ => some reverseNumber
  | 0x4d :: 0x89 :: 0xc1 :: _ => some copyNumber
  | 0x49 :: 0xc1 :: 0xe1 :: 0x20 :: _ => some shiftLeft
  | 0x4c :: 0x31 :: 0xc8 :: _ => some xorLowIV
  | 0x49 :: 0xc1 :: 0xe8 :: 0x20 :: _ => some shiftRight
  | 0x44 :: 0x31 :: 0xc1 :: _ => some xorHighIV
  | 0x48 :: 0x89 :: 0x02 :: _ => some storeLow
  | 0x89 :: 0x4a :: 0x08 :: _ => some storeHigh
  | 0xc7 :: 0x42 :: 0x0c :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ => some storePadding
  | 0x31 :: 0xc0 :: _ => some clearStatus
  | 0xc3 :: _ => some returnInstruction
  | _ => none

def memoryImage (base : Val) (memory : Mem) : List UInt8 :=
  (List.range byteImage.length).map (fun i => UInt8.ofBitVec (memory.read (base + BitVec.ofNat 64 i)))
def fetch (base : Val) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop ((s.rip - base).toNat))
def executePrefix (n : Nat) (s : Cpu) : Cpu :=
  (instructions.take n).foldl (fun state instruction => step instruction state) s
def call (s : Cpu) : Cpu := executePrefix 14 s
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
    | .mov width _ (.mem ea) => some (ea.addr s next, width.bytes)
    | .ret => some (s.regs.rsp, 8)
    | _ => none,
    match i.op with
    | .mov width (.mem ea) _ => some (ea.addr s next, width.bytes)
    | _ => none)
def modeledTrace (s : Cpu) : List TraceEvent :=
  (List.range 14).map (fun n => observe instructions[n]! (executePrefix n s))

end Quic.Nonce.X86_64
