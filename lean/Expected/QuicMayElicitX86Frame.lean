import Expected.QuicMayElicitX86Exit

namespace Quic.MayElicit.X86Frame

open X86

def spill (register : GPR) (off : Val) (width : Nat) : Instr :=
  ⟨.mov .q (.mem { base := some .rsp, disp := off }) (.reg register), width⟩

def byteInstructions : List (List UInt8 × Instr) :=
  [([0x48,0x83,0xec,0x38], ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩),
   ([0x48,0x89,0x3c,0x24], spill .rdi 0 4),
   ([0x48,0x89,0x74,0x24,0x08], spill .rsi 8 5),
   ([0x48,0x89,0x54,0x24,0x10], spill .rdx 16 5),
   ([0x48,0x89,0x4c,0x24,0x18], spill .rcx 24 5),
   ([0x4c,0x89,0x44,0x24,0x20], spill .r8 32 5),
   ([0x48,0x8d,0x74,0x24,0x28], ⟨.lea .q .rsi { base := some .rsp, disp := 40 }, 5⟩),
   ([0xe8,0x1a,0xa2,0xff,0xff], ⟨.call (.rel (-0x5de6)), 5⟩)]

def prefixBytes : List UInt8 := byteInstructions.flatMap Prod.fst

def decode (bs : List UInt8) : Option Instr :=
  (byteInstructions.find? fun row => bs.take row.1.length == row.1).map Prod.snd

def fetch (base : Val) (s : Cpu) : Option Instr :=
  let image := (List.range prefixBytes.length).map fun i =>
    UInt8.ofBitVec (s.mem.read (base + BitVec.ofNat 64 i))
  decode (image.drop (s.rip - base).toNat)

def fetched (base : Val) : Cpu → Nat → Option Cpu
  | s, 0 => some s
  | s, n+1 => do
    let i ← fetch base s
    fetched base (step i s) n

def frame (s : Cpu) : Val := s.regs.rsp - 56

def spilled (s : Cpu) : List (Val × Val) :=
  [(frame s, s.regs.rdi), (frame s + 8, s.regs.rsi), (frame s + 16, s.regs.rdx),
   (frame s + 24, s.regs.rcx), (frame s + 32, s.regs.r8), (s.regs.rsp - 64, s.rip + 38)]

def expectedMem (s : Cpu) : Mem :=
  (spilled s).foldl (fun m (p, v) => m.writeSize .q p v) s.mem

structure Entry (base : Val) (s : Cpu) : Prop where
  ip : s.rip = base
  running : s.ms = none
  image : ∀ i : Fin prefixBytes.length,
    s.mem.read (base + BitVec.ofNat 64 i.val) = prefixBytes[i.val].toBitVec
  separated : ∀ i j, i < 64 → j < prefixBytes.length →
    s.regs.rsp - 64 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j
  destinationCanonical : canonical (base - 0x5dc0) = true

def PrefixExpected : Prop :=
  ∀ base s, Entry base s →
    ∃ t, fetched base s 8 = some t ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp - 64 ∧
      t.rip = base - 0x5dc0 ∧ t.mem = expectedMem s ∧
      t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = frame s + 40 ∧ t.flags.df = s.flags.df ∧ abi t = abi s

end Quic.MayElicit.X86Frame
