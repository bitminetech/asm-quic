import X86.Semantics

namespace Quic.Room.X86_64

open X86

def sizeInput : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdi }), 3⟩
def header : Instr := ⟨.bin .sub .q (.reg .rax) (.imm 24), 4⟩
def countInput : Instr := ⟨.bin .sub .q (.reg .rax) (.mem { base := some .rdi, disp := 16 }), 4⟩
def zero : Instr := ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩
def reserveInput : Instr := ⟨.bin .sub .q (.reg .rax) (.mem { base := some .rsi }), 3⟩
def selectRoom : Instr := ⟨.cmov .b .q .rax (.reg .rcx), 4⟩
def store : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩
def status : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def returnInst : Instr := ⟨.ret, 1⟩

def instructions : List Instr :=
  [sizeInput, header, countInput, zero, reserveInput, selectRoom, store, status, returnInst]

def offsets : List Nat := [0, 3, 7, 11, 13, 16, 20, 23, 25]

def byteImage : List UInt8 :=
  [0x48, 0x8b, 0x07,
   0x48, 0x83, 0xe8, 0x18,
   0x48, 0x2b, 0x47, 0x10,
   0x31, 0xc9,
   0x48, 0x2b, 0x06,
   0x48, 0x0f, 0x42, 0xc1,
   0x48, 0x89, 0x02,
   0x31, 0xc0,
   0xc3]

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x07 :: _ => some sizeInput
  | 0x48 :: 0x83 :: 0xe8 :: 0x18 :: _ => some header
  | 0x48 :: 0x2b :: 0x47 :: 0x10 :: _ => some countInput
  | 0x31 :: 0xc9 :: _ => some zero
  | 0x48 :: 0x2b :: 0x06 :: _ => some reserveInput
  | 0x48 :: 0x0f :: 0x42 :: 0xc1 :: _ => some selectRoom
  | 0x48 :: 0x89 :: 0x02 :: _ => some store
  | 0x31 :: 0xc0 :: _ => some status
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
    | .mov width _ (.mem ea) | .bin .sub width _ (.mem ea) => some (ea.addr s next, width.bytes)
    | .ret => some (s.regs.rsp, 8)
    | _ => none,
    match i.op with
    | .mov width (.mem ea) _ => some (ea.addr s next, width.bytes)
    | _ => none)

def trace (s : Cpu) :=
  (List.range instructions.length).map fun n => observe instructions[n]! (executePrefix s n)

end Quic.Room.X86_64
