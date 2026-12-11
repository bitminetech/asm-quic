import X86.Semantics

namespace Quic.CheckAddr.X86_64

open X86

def familyInput : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi }), 3⟩
def familyMask : Instr := ⟨.bin .and .q (.reg .rcx) (.imm 0xfffffffffffffffd), 4⟩
def familyCheck : Instr := ⟨.bin .xor .q (.reg .rcx) (.imm 4), 4⟩
def portInput : Instr := ⟨.mov .q (.reg .rdx) (.mem { base := some .rdi, disp := 8 }), 4⟩
def portCheck : Instr := ⟨.shift .shr .q (.reg .rdx) (.imm8 16), 4⟩
def zero : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def combine : Instr := ⟨.bin .or .q (.reg .rcx) (.reg .rdx), 3⟩
def selectValid : Instr := ⟨.setcc .e (.reg .rax), 3⟩
def store : Instr := ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
def status : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def returnInst : Instr := ⟨.ret, 1⟩

def instructions : List Instr :=
  [familyInput, familyMask, familyCheck, portInput, portCheck, zero, combine, selectValid, store, status, returnInst]

def offsets : List Nat := [0, 3, 7, 11, 15, 19, 21, 24, 27, 30, 32]
def byteImage : List UInt8 :=
  [0x48, 0x8b, 0x0f,
   0x48, 0x83, 0xe1, 0xfd,
   0x48, 0x83, 0xf1, 0x04,
   0x48, 0x8b, 0x57, 0x08,
   0x48, 0xc1, 0xea, 0x10,
   0x31, 0xc0,
   0x48, 0x09, 0xd1,
   0x0f, 0x94, 0xc0,
   0x48, 0x89, 0x06,
   0x31, 0xc0,
   0xc3]

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x0f :: _ => some familyInput
  | 0x48 :: 0x83 :: 0xe1 :: 0xfd :: _ => some familyMask
  | 0x48 :: 0x83 :: 0xf1 :: 0x04 :: _ => some familyCheck
  | 0x48 :: 0x8b :: 0x57 :: 0x08 :: _ => some portInput
  | 0x48 :: 0xc1 :: 0xea :: 0x10 :: _ => some portCheck
  | 0x31 :: 0xc0 :: _ => some zero
  | 0x48 :: 0x09 :: 0xd1 :: _ => some combine
  | 0x0f :: 0x94 :: 0xc0 :: _ => some selectValid
  | 0x48 :: 0x89 :: 0x06 :: _ => some store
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

end Quic.CheckAddr.X86_64
