import X86.Semantics

namespace Quic.StreamResetAcked.X86_64

open X86

def markFlags : Instr := ⟨.bin .or .q (.mem { base := some .rdi }) (.imm 64), 4⟩
def clearStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def returnInstruction : Instr := ⟨.ret, 1⟩

def instructions : List Instr := [markFlags, clearStatus, returnInstruction]

def byteImage : List UInt8 := [0x48, 0x83, 0x0f, 0x40, 0x31, 0xc0, 0xc3]

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x83 :: 0x0f :: 0x40 :: _ => some markFlags
  | 0x31 :: 0xc0 :: _ => some clearStatus
  | 0xc3 :: _ => some returnInstruction
  | _ => none

def offsets : List Nat := [0, 4, 6]
def memoryImage (base : Val) (memory : Mem) : List UInt8 :=
  (List.range byteImage.length).map (fun i => UInt8.ofBitVec (memory.read (base + BitVec.ofNat 64 i)))
def fetch (base : Val) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop ((s.rip - base).toNat))
def executePrefix (n : Nat) (s : Cpu) : Cpu :=
  (instructions.take n).foldl (fun state instruction => step instruction state) s
def call (s : Cpu) : Cpu := executePrefix 3 s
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
    | .bin .or width (.mem ea) _ => some (ea.addr s next, width.bytes)
    | .ret => some (s.regs.rsp, 8)
    | _ => none,
    match i.op with
    | .bin .or width (.mem ea) _ => some (ea.addr s next, width.bytes)
    | _ => none)
def modeledTrace (s : Cpu) : List TraceEvent :=
  (List.range 3).map (fun n => observe instructions[n]! (executePrefix n s))

end Quic.StreamResetAcked.X86_64
