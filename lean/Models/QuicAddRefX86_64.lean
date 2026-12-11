import X86.Semantics

namespace Quic.AddRef.X86_64
open X86

def ea (base : GPR) (disp : Val := 0) : Ea := { base := some base, disp }

def readCount : Instr := ⟨.mov .q (.reg .rcx) (.mem (ea .rdi 48)), 4⟩
def copyCount : Instr := ⟨.mov .q (.reg .rdx) (.reg .rcx), 3⟩
def scaleSlot : Instr := ⟨.shift .shl .q (.reg .rdx) (.imm8 4), 4⟩
def slotAddress : Instr := ⟨.lea .q .rdx { base := some .rdi, index := some .rdx, disp := 64 }, 5⟩
def readLow : Instr := ⟨.mov .q (.reg .r8) (.mem (ea .rsi)), 3⟩
def readHigh : Instr := ⟨.mov .q (.reg .r9) (.mem (ea .rsi 8)), 4⟩
def storeLow : Instr := ⟨.mov .q (.mem (ea .rdx)) (.reg .r8), 3⟩
def storeHigh : Instr := ⟨.mov .q (.mem (ea .rdx 8)) (.reg .r9), 4⟩
def increment : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩
def storeCount : Instr := ⟨.mov .q (.mem (ea .rdi 48)) (.reg .rcx), 4⟩
def success : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def returnInst : Instr := ⟨.ret, 1⟩

def instructions : List Instr :=
  [readCount, copyCount, scaleSlot, slotAddress, readLow, readHigh, storeLow,
   storeHigh, increment, storeCount, success, returnInst]

def offsets : List Nat := [0, 4, 7, 11, 16, 19, 23, 26, 30, 34, 38, 40]
def byteImage : List UInt8 :=
  [0x48, 0x8b, 0x4f, 0x30,
   0x48, 0x89, 0xca,
   0x48, 0xc1, 0xe2, 0x04,
   0x48, 0x8d, 0x54, 0x17, 0x40,
   0x4c, 0x8b, 0x06,
   0x4c, 0x8b, 0x4e, 0x08,
   0x4c, 0x89, 0x02,
   0x4c, 0x89, 0x4a, 0x08,
   0x48, 0x83, 0xc1, 0x01,
   0x48, 0x89, 0x4f, 0x30,
   0x31, 0xc0,
   0xc3]

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x4f :: 0x30 :: _ => some readCount
  | 0x48 :: 0x89 :: 0xca :: _ => some copyCount
  | 0x48 :: 0xc1 :: 0xe2 :: 0x04 :: _ => some scaleSlot
  | 0x48 :: 0x8d :: 0x54 :: 0x17 :: 0x40 :: _ => some slotAddress
  | 0x4c :: 0x8b :: 0x06 :: _ => some readLow
  | 0x4c :: 0x8b :: 0x4e :: 0x08 :: _ => some readHigh
  | 0x4c :: 0x89 :: 0x02 :: _ => some storeLow
  | 0x4c :: 0x89 :: 0x4a :: 0x08 :: _ => some storeHigh
  | 0x48 :: 0x83 :: 0xc1 :: 0x01 :: _ => some increment
  | 0x48 :: 0x89 :: 0x4f :: 0x30 :: _ => some storeCount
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
    | .mov width _ (.mem ea) => some (ea.addr s next, width.bytes)
    | .ret => some (s.regs.rsp, 8)
    | _ => none,
    match i.op with
    | .mov width (.mem ea) _ => some (ea.addr s next, width.bytes)
    | _ => none)

def trace (s : Cpu) :=
  (List.range instructions.length).map fun n => observe instructions[n]! (executePrefix s n)

def packet (s : Cpu) := s.regs.rdi
def input (s : Cpu) := s.regs.rsi
def used (s : Cpu) := s.mem.readSize .q (packet s + 48)
def targetSlot (s : Cpu) := packet s + (used s <<< 4) + 64
def lo (s : Cpu) := s.mem.readSize .q (input s)
def hi (s : Cpu) := s.mem.readSize .q (input s + 8)

def afterLow (s : Cpu) := s.mem.writeSize .q (targetSlot s) (lo s)
def afterHigh (s : Cpu) := (afterLow s).writeSize .q (targetSlot s + 8) (hi s)
def afterCount (s : Cpu) := (afterHigh s).writeSize .q (packet s + 48) (used s + 1)

def nonvolatile (s : Cpu) :=
  (s.regs.rbx, s.regs.rbp, s.regs.r12, s.regs.r13, s.regs.r14, s.regs.r15)
def ambient (s : Cpu) := (s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx, s.flags.df)

abbrev Event := Val × Option (Val × Nat) × Option (Val × Nat)

def expectedTrace (s : Cpu) : List Event :=
  [(s.rip, some (packet s + 48, 8), none), (s.rip + 4, none, none), (s.rip + 7, none, none),
   (s.rip + 11, none, none), (s.rip + 16, some (input s, 8), none),
   (s.rip + 19, some (input s + 8, 8), none), (s.rip + 23, none, some (targetSlot s, 8)),
   (s.rip + 26, none, some (targetSlot s + 8, 8)), (s.rip + 30, none, none),
   (s.rip + 34, none, some (packet s + 48, 8)), (s.rip + 38, none, none),
   (s.rip + 40, some (s.regs.rsp, 8), none)]

end Quic.AddRef.X86_64
