import X86.Semantics

namespace Quic.StreamRef.X86_64
open X86

def ea (base : GPR) (disp : Val := 0) : Ea := { base := some base, disp }

def readCount : Instr := ⟨.mov .q (.reg .r8) (.mem (ea .rcx 48)), 4⟩
def copyCount : Instr := ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩
def scaleSlot : Instr := ⟨.shift .shl .q (.reg .r9) (.imm8 4), 4⟩
def slotAddress : Instr := ⟨.lea .q .r9 { base := some .rcx, index := some .r9, disp := 64 }, 5⟩
def readKind : Instr := ⟨.movx .zero .d .b .rdi (.mem (ea .rdi)), 3⟩
def readGeneration : Instr := ⟨.movx .zero .d .w .rsi (.mem (ea .rsi)), 3⟩
def shiftGeneration : Instr := ⟨.shift .shl .d (.reg .rsi) (.imm8 16), 3⟩
def mergeGeneration : Instr := ⟨.bin .or .d (.reg .rdi) (.reg .rsi), 2⟩
def readSlot : Instr := ⟨.mov .d (.reg .rdx) (.mem (ea .rdx)), 2⟩
def shiftSlot : Instr := ⟨.shift .shl .q (.reg .rdx) (.imm8 32), 4⟩
def mergeSlot : Instr := ⟨.bin .or .q (.reg .rdx) (.reg .rdi), 3⟩
def storeLow : Instr := ⟨.mov .q (.mem (ea .r9)) (.reg .rdx), 3⟩
def storeHigh : Instr := ⟨.mov .q (.mem (ea .r9 8)) (.imm 0), 8⟩
def increment : Instr := ⟨.bin .add .q (.reg .r8) (.imm 1), 4⟩
def storeCount : Instr := ⟨.mov .q (.mem (ea .rcx 48)) (.reg .r8), 4⟩
def success : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def returnInst : Instr := ⟨.ret, 1⟩

def instructions : List Instr :=
  [readCount, copyCount, scaleSlot, slotAddress, readKind,
   readGeneration, shiftGeneration, mergeGeneration, readSlot, shiftSlot,
   mergeSlot, storeLow, storeHigh, increment, storeCount,
   success, returnInst]

def offsets : List Nat := [0, 4, 7, 11, 16, 19, 22, 25, 27, 29, 33, 36, 39, 47, 51, 55, 57]
def byteImage : List UInt8 :=
  [0x4c, 0x8b, 0x41, 0x30,
   0x4d, 0x89, 0xc1,
   0x49, 0xc1, 0xe1, 0x04,
   0x4e, 0x8d, 0x4c, 0x09, 0x40,
   0x0f, 0xb6, 0x3f,
   0x0f, 0xb7, 0x36,
   0xc1, 0xe6, 0x10,
   0x09, 0xf7,
   0x8b, 0x12,
   0x48, 0xc1, 0xe2, 0x20,
   0x48, 0x09, 0xfa,
   0x49, 0x89, 0x11,
   0x49, 0xc7, 0x41, 0x08, 0x00, 0x00, 0x00, 0x00,
   0x49, 0x83, 0xc0, 0x01,
   0x4c, 0x89, 0x41, 0x30,
   0x31, 0xc0,
   0xc3]

def decode : List UInt8 → Option Instr
  | 0x4c :: 0x8b :: 0x41 :: 0x30 :: _ => some readCount
  | 0x4d :: 0x89 :: 0xc1 :: _ => some copyCount
  | 0x49 :: 0xc1 :: 0xe1 :: 0x04 :: _ => some scaleSlot
  | 0x4e :: 0x8d :: 0x4c :: 0x09 :: 0x40 :: _ => some slotAddress
  | 0x0f :: 0xb6 :: 0x3f :: _ => some readKind
  | 0x0f :: 0xb7 :: 0x36 :: _ => some readGeneration
  | 0xc1 :: 0xe6 :: 0x10 :: _ => some shiftGeneration
  | 0x09 :: 0xf7 :: _ => some mergeGeneration
  | 0x8b :: 0x12 :: _ => some readSlot
  | 0x48 :: 0xc1 :: 0xe2 :: 0x20 :: _ => some shiftSlot
  | 0x48 :: 0x09 :: 0xfa :: _ => some mergeSlot
  | 0x49 :: 0x89 :: 0x11 :: _ => some storeLow
  | 0x49 :: 0xc7 :: 0x41 :: 0x08 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ => some storeHigh
  | 0x49 :: 0x83 :: 0xc0 :: 0x01 :: _ => some increment
  | 0x4c :: 0x89 :: 0x41 :: 0x30 :: _ => some storeCount
  | 0x31 :: 0xc0 :: _ => some success
  | 0xc3 :: _ => some returnInst
  | _ => none

def memoryImage (base : Val) (memory : Mem) : List UInt8 :=
  (List.range byteImage.length).map fun i => UInt8.ofBitVec (memory.read (base + BitVec.ofNat 64 i))

def fetch (base : Val) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop ((s.rip - base).toNat))

def executePrefix (s : Cpu) (n : Nat) : Cpu :=
  (instructions.take n).foldl (fun state instruction => step instruction state) s

def runFetched (base : Val) (s : Cpu) : Nat → Option Cpu
  | 0 => some s
  | n + 1 => do
      let state ← runFetched base s n
      let instruction ← fetch base state
      pure (step instruction state)

def observe (i : Instr) (s : Cpu) : Val × Option (Val × Nat) × Option (Val × Nat) :=
  let next := s.rip + BitVec.ofNat 64 i.len
  (s.rip,
    match i.op with
    | .movx _ _ width _ (.mem ea) => some (ea.addr s next, width.bytes)
    | .mov width _ (.mem ea) => some (ea.addr s next, width.bytes)
    | .ret => some (s.regs.rsp, 8)
    | _ => none,
    match i.op with
    | .mov width (.mem ea) _ => some (ea.addr s next, width.bytes)
    | _ => none)

def trace (s : Cpu) :=
  (List.range instructions.length).map fun n => observe instructions[n]! (executePrefix s n)

def packet (s : Cpu) := s.regs.rcx
def kindPtr (s : Cpu) := s.regs.rdi
def generationPtr (s : Cpu) := s.regs.rsi
def slotPtr (s : Cpu) := s.regs.rdx
def used (s : Cpu) := s.mem.readSize .q (packet s + 48)
def targetSlot (s : Cpu) := packet s + (used s <<< 4) + 64
def kind (s : Cpu) := s.mem.readSize .q (kindPtr s)
def generation (s : Cpu) : BitVec 32 := (s.mem.readSize .d (generationPtr s)).setWidth 32
def slot (s : Cpu) := s.mem.readSize .q (slotPtr s)
def lo (s : Cpu) :=
  (s.mem.readSize .b (kindPtr s) ||| (s.mem.readSize .w (generationPtr s) <<< 16)) |||
  (s.mem.readSize .d (slotPtr s) <<< 32)
def hi (_ : Cpu) : Val := 0

def afterLow (s : Cpu) := s.mem.writeSize .q (targetSlot s) (lo s)
def afterHigh (s : Cpu) := (afterLow s).writeSize .q (targetSlot s + 8) (hi s)
def afterCount (s : Cpu) := (afterHigh s).writeSize .q (packet s + 48) (used s + 1)

def nonvolatile (s : Cpu) :=
  (s.regs.rbx, s.regs.rbp, s.regs.r12, s.regs.r13, s.regs.r14, s.regs.r15)
def ambient (s : Cpu) := (s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx, s.flags.df)

abbrev Event := Val × Option (Val × Nat) × Option (Val × Nat)

def expectedTrace (s : Cpu) : List Event :=
  [(s.rip, some (packet s + 48, 8), none),
   (s.rip + 4, none, none),
   (s.rip + 7, none, none),
   (s.rip + 11, none, none),
   (s.rip + 16, some (kindPtr s, 1), none),
   (s.rip + 19, some (generationPtr s, 2), none),
   (s.rip + 22, none, none),
   (s.rip + 25, none, none),
   (s.rip + 27, some (slotPtr s, 4), none),
   (s.rip + 29, none, none),
   (s.rip + 33, none, none),
   (s.rip + 36, none, some (targetSlot s, 8)),
   (s.rip + 39, none, some (targetSlot s + 8, 8)),
   (s.rip + 47, none, none),
   (s.rip + 51, none, some (packet s + 48, 8)),
   (s.rip + 55, none, none),
   (s.rip + 57, some (s.regs.rsp, 8), none)]

end Quic.StreamRef.X86_64
