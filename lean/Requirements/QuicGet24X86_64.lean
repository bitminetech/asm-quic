import Models.QuicGet24X86_64
import Reference.QuicGet24

namespace Quic.Get24.X86_64

open X86

/-- Caller and loader conditions for this scoped x86 model. Permission predicates
are supplied by the enclosing memory model; the x86 model itself has total memory. -/
structure Entry (s : Cpu) (base : Val) (readable writable executable : Val → Prop) : Prop where
  running : s.ms = none
  image : memoryImage base s.mem = byteImage
  ip : s.rip = base
  canonicalReturn : canonical (s.mem.readSize .q s.regs.rsp) = true
  inputAligned : s.regs.rdi.toNat % 8 = 0
  outputAligned : s.regs.rsi.toNat % 8 = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  inputReadable : ∀ i, i < 3 → readable (s.regs.rdi + BitVec.ofNat 64 i)
  outputWritable : ∀ i, i < 8 → writable (s.regs.rsi + BitVec.ofNat 64 i)
  stackReadable : ∀ i, i < 8 → readable (s.regs.rsp + BitVec.ofNat 64 i)
  codeExecutable : ∀ i, i < byteImage.length → executable (base + BitVec.ofNat 64 i)
  outputInput : ∀ i j, i < 3 → j < 8 →
    s.regs.rdi + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j
  outputStack : ∀ i j, i < 8 → j < 8 →
    s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j
  outputCode : ∀ i j, i < byteImage.length → j < 8 →
    base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j

/-- A scoped execution claim. Full baseline properties and artifact identity are
separate obligations; this statement must not be registered as `equal`. -/
def ScopedExpected : Prop :=
  ∀ (s : Cpu) (base : Val) (readable writable executable : Val → Prop),
    Entry s base readable writable executable →
    let value := BitVec.ofNat 64 (Quic.Get24.reference
      (UInt8.ofBitVec (s.mem.read s.regs.rdi))
      (UInt8.ofBitVec (s.mem.read (s.regs.rdi + 1)))
      (UInt8.ofBitVec (s.mem.read (s.regs.rdi + 2))))
    runFetched base s 10 = some (call s) ∧
      (call s).mem = s.mem.writeSize .q s.regs.rsi value ∧
      (call s).regs.rax = 0 ∧ (call s).regs.rsp = s.regs.rsp + 8 ∧
      (call s).rip = s.mem.readSize .q s.regs.rsp ∧ (call s).ms = none ∧
      nonvolatile (call s) = nonvolatile s ∧ ambient (call s) = ambient s ∧
      ∀ address, (∀ i, i < 8 → address ≠ s.regs.rsi + BitVec.ofNat 64 i) →
        (call s).mem.read address = s.mem.read address

end Quic.Get24.X86_64
