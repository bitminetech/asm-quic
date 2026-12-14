import Models.QuicRingFreeX86_64

namespace Quic.MayElicit.X86Frame

open X86

def abi (s : Cpu) :=
  (Quic.RingFree.X86_64.nonvolatile s, Quic.RingFree.X86_64.ambient s)

def exitByteInstructions : List (List UInt8 × Instr) :=
  [([0x48,0x23,0x44,0x24,0x28], ⟨.bin .and .q (.reg .rax) (.mem { base := some .rsp, disp := 40 }), 5⟩),
   ([0x49,0x89,0x00], ⟨.mov .q (.mem { base := some .r8 }) (.reg .rax), 3⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x83,0xc4,0x38], ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def exitBytes : List UInt8 := exitByteInstructions.flatMap Prod.fst

def exitDecode (bs : List UInt8) : Option Instr :=
  (exitByteInstructions.find? fun row => bs.take row.1.length == row.1).map Prod.snd

def exitFetch (base : Val) (s : Cpu) : Option Instr :=
  let image := (List.range exitBytes.length).map fun i =>
    UInt8.ofBitVec (s.mem.read (base + BitVec.ofNat 64 i))
  exitDecode (image.drop (s.rip - base).toNat)

def exitFetched (base : Val) : Cpu → Nat → Option Cpu
  | s, 0 => some s
  | s, n+1 => do
    let i ← exitFetch base s
    exitFetched base (step i s) n

def exitResult (s : Cpu) : Val := s.regs.rax &&& s.mem.readSize .q (s.regs.rsp + 40)
def exitMemory (s : Cpu) : Mem := s.mem.writeSize .q s.regs.r8 (exitResult s)
def returnTarget (s : Cpu) : Val := s.mem.readSize .q (s.regs.rsp + 56)

structure ExitEntry (base : Val) (s : Cpu) : Prop where
  ip : s.rip = base
  running : s.ms = none
  image : ∀ i : Fin exitBytes.length,
    s.mem.read (base + BitVec.ofNat 64 i.val) = exitBytes[i.val].toBitVec
  codeSeparate : ∀ i j, i < 8 → j < exitBytes.length →
    s.regs.r8 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j
  returnSeparate : ∀ i j, i < 8 → j < 8 →
    s.regs.r8 + BitVec.ofNat 64 i ≠ s.regs.rsp + 56 + BitVec.ofNat 64 j
  returnCanonical : canonical (returnTarget s) = true

/-- The base at this cutpoint is the gate's linked address plus 147. -/
def ExitExpected : Prop :=
  ∀ base s, ExitEntry base s →
    ∃ t, exitFetched base s 5 = some t ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp + 64 ∧ t.rip = returnTarget s ∧
      t.mem = exitMemory s ∧ t.regs.rax = 0 ∧ abi t = abi s

end Quic.MayElicit.X86Frame
