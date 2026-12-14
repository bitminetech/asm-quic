import Expected.QuicMayElicit
import Expected.QuicMayElicitX86Exit

namespace Quic.MayElicit.X86Frame

open X86

def middleByteInstructions : List (List UInt8 × Instr) :=
  [([0x48,0x8b,0x3c,0x24], ⟨.mov .q (.reg .rdi) (.mem { base := some .rsp }), 4⟩),
   ([0x48,0x8b,0x74,0x24,0x08], ⟨.mov .q (.reg .rsi) (.mem { base := some .rsp, disp := 8 }), 5⟩),
   ([0x48,0x8b,0x54,0x24,0x10], ⟨.mov .q (.reg .rdx) (.mem { base := some .rsp, disp := 16 }), 5⟩),
   ([0x48,0x8b,0x4c,0x24,0x18], ⟨.mov .q (.reg .rcx) (.mem { base := some .rsp, disp := 24 }), 5⟩),
   ([0x4c,0x8b,0x44,0x24,0x20], ⟨.mov .q (.reg .r8) (.mem { base := some .rsp, disp := 32 }), 5⟩),
   ([0x48,0x83,0x7e,0x08,0x06], ⟨.bin .cmp .q (.mem { base := some .rsi, disp := 8 }) (.imm 6), 5⟩),
   ([0x0f,0x92,0xc0], ⟨.setcc .b (.reg .rax), 3⟩),
   ([0x48,0x83,0x39,0x00], ⟨.bin .cmp .q (.mem { base := some .rcx }) (.imm 0), 4⟩),
   ([0x41,0x0f,0x94,0xc1], ⟨.setcc .e (.reg .r9), 4⟩),
   ([0x44,0x08,0xc8], ⟨.bin .or .b (.reg .rax) (.reg .r9), 3⟩),
   ([0x48,0xf7,0x06,0x02,0x00,0x00,0x00], ⟨.bin .test .q (.mem { base := some .rsi }) (.imm 2), 7⟩),
   ([0x41,0x0f,0x95,0xc1], ⟨.setcc .ne (.reg .r9), 4⟩),
   ([0x48,0xf7,0x02,0x08,0x00,0x00,0x00], ⟨.bin .test .q (.mem { base := some .rdx }) (.imm 8), 7⟩),
   ([0x41,0x0f,0x95,0xc2], ⟨.setcc .ne (.reg .r10), 4⟩),
   ([0x45,0x08,0xd1], ⟨.bin .or .b (.reg .r9) (.reg .r10), 3⟩),
   ([0x4c,0x8b,0x97,0xb0,0x08,0x00,0x00], ⟨.mov .q (.reg .r10) (.mem { base := some .rdi, disp := 2224 }), 7⟩),
   ([0x49,0x81,0xc2,0xb0,0x04,0x00,0x00], ⟨.bin .add .q (.reg .r10) (.imm 1200), 7⟩),
   ([0x41,0x0f,0x93,0xc3], ⟨.setcc .ae (.reg .r11), 4⟩),
   ([0x4c,0x3b,0x97,0xb8,0x08,0x00,0x00], ⟨.bin .cmp .q (.reg .r10) (.mem { base := some .rdi, disp := 2232 }), 7⟩),
   ([0x41,0x0f,0x96,0xc2], ⟨.setcc .be (.reg .r10), 4⟩),
   ([0x45,0x20,0xda], ⟨.bin .and .b (.reg .r10) (.reg .r11), 3⟩),
   ([0x45,0x08,0xd1], ⟨.bin .or .b (.reg .r9) (.reg .r10), 3⟩),
   ([0x44,0x20,0xc8], ⟨.bin .and .b (.reg .rax) (.reg .r9), 3⟩),
   ([0x0f,0xb6,0xc0], ⟨.movx .zero .d .b .rax (.reg .rax), 3⟩)]

def middleBytes : List UInt8 := middleByteInstructions.flatMap Prod.fst

def middleDecode (bs : List UInt8) : Option Instr :=
  (middleByteInstructions.find? fun row => bs.take row.1.length == row.1).map Prod.snd

def middleFetch (base : Val) (s : Cpu) : Option Instr :=
  let image := (List.range middleBytes.length).map fun i =>
    UInt8.ofBitVec (s.mem.read (base + BitVec.ofNat 64 i))
  middleDecode (image.drop (s.rip - base).toNat)

def middleFetched (base : Val) : Cpu → Nat → Option Cpu
  | s, 0 => some s
  | s, n+1 => do
    let i ← middleFetch base s
    middleFetched base (step i s) n

def saved (s : Cpu) (k : Val) := s.mem.readSize .q (s.regs.rsp + k)

def resumeInput (s : Cpu) : Input where
  sentCount := .ofBitVec (s.mem.readSize .q (saved s 0 + 0x8a8))
  sentCapacity := .ofBitVec (s.mem.readSize .q (saved s 0 + 0x898))
  inFlight := .ofBitVec (s.mem.readSize .q (saved s 0 + 0x8b0))
  congestionWindow := .ofBitVec (s.mem.readSize .q (saved s 0 + 0x8b8))
  packetFlags := .ofBitVec (s.mem.readSize .q (saved s 8))
  referenceCount := .ofBitVec (s.mem.readSize .q (saved s 8 + 8))
  spaceFlags := .ofBitVec (s.mem.readSize .q (saved s 16))
  needsReference := .ofBitVec (s.mem.readSize .q (saved s 24))

structure MiddleEntry (base : Val) (s : Cpu) : Prop where
  ip : s.rip = base
  running : s.ms = none
  image : ∀ i : Fin middleBytes.length,
    s.mem.read (base + BitVec.ofNat 64 i.val) = middleBytes[i.val].toBitVec

/-- Start at the return address of the call, 38 bytes from gate entry. -/
def MiddleExpected : Prop :=
  ∀ base s, MiddleEntry base s →
    ∃ t, middleFetched base s 24 = some t ∧ t.ms = none ∧
      t.rip = base + 109 ∧ t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp ∧
      t.regs.r8 = saved s 32 ∧ abi t = abi s ∧
      (RingCutpoint (resumeInput s) (saved s 40) →
        exitResult t = (decisionWord (resumeInput s)).toBitVec)


structure SuffixEntry (base : Val) (s : Cpu) : Prop extends MiddleEntry base s where
  exitImage : ∀ i : Fin exitBytes.length,
    s.mem.read (base + 109 + BitVec.ofNat 64 i.val) = exitBytes[i.val].toBitVec
  codeSeparate : ∀ i j, i < 8 → j < exitBytes.length →
    saved s 32 + BitVec.ofNat 64 i ≠ base + 109 + BitVec.ofNat 64 j
  returnSeparate : ∀ i j, i < 8 → j < 8 →
    saved s 32 + BitVec.ofNat 64 i ≠ s.regs.rsp + 56 + BitVec.ofNat 64 j
  returnCanonical : canonical (returnTarget s) = true

def SuffixExpected : Prop :=
  ∀ base s, SuffixEntry base s → RingCutpoint (resumeInput s) (saved s 40) →
    ∃ u t, middleFetched base s 24 = some u ∧ exitFetched (base + 109) u 5 = some t ∧
      t.ms = none ∧ t.regs.rsp = s.regs.rsp + 64 ∧ t.rip = returnTarget s ∧
      t.mem = s.mem.writeSize .q (saved s 32) (decisionWord (resumeInput s)).toBitVec ∧
      t.regs.rax = 0 ∧ abi t = abi s

end Quic.MayElicit.X86Frame
