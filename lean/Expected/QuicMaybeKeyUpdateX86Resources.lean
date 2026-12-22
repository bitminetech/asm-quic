import Expected.QuicMaybeKeyUpdateX86Entry

namespace Quic.KeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.KeyUpdate.Registered
open Quic.MessageHash
open Quic.ExpandLabel.X86_64 (OS)

structure Resources (os : OS) (base : Val) (s : Cpu) : Prop where
  codeEnd : base.toNat + 444 ≤ 2^64
  code : readsImage s.mem.read base x86Image
  codeSeparate : ∀ i < 444, let a := offset base i; stackFree s a ∧ ¬writable (pointers base s) a
  codeValid : ∀ i < 444, canonical (offset base i) = true
  stackValid : ∀ a, ¬stackFree s a → canonical a = true
  inputs : Buffers (bottom s) 1856 (pointers base s)
  labels : Constants (pointers base s) s.mem.read
  allowed : s.mem.readSize .q (s.regs.rbx+16) = 0 ∨ s.mem.readSize .q (s.regs.rbx+16) = 1
  phaseBit : s.mem.readSize .q (s.regs.rbx+1992) = 0 ∨ s.mem.readSize .q (s.regs.rbx+1992) = 1
  connValid : ∀ i < 2024, canonical (offset s.regs.rbx i) = true
  copyEnd : (copyPC base).toNat + 11 ≤ 2^64
  copyLoaded : Quic.Copy.X86_64.HasImage (copyPC base) s.mem
  copySeparate : ∀ i < 11, let a := offset (copyPC base) i
    stackFree s a ∧ ¬writable (pointers base s) a ∧ canonical a = true
  nextValid : canonical (nextPC base) = true
  childValid : canonical (childPC base) = true
  expandValid : canonical (expandPC base) = true
  grants : Grants os base s

end Quic.KeyUpdate.X86_64

namespace Quic.PhaseStart.X86_64
open X86
open Quic.PTOPeriodUncapped (apart extent connectionSize delayOffset smoothOffset varianceOffset countOffset Event)
open Quic.PTOPeriodUncapped.X86_64 (address)

structure Resources (base : Word) (s : Cpu) (readable writable executable : Word → Prop) : Prop where
  image : memoryImage base s.mem = byteImage
  ptoImage : Quic.PTOPeriodUncapped.X86_64.memoryImage (ptoBase base) s.mem = Quic.PTOPeriodUncapped.X86_64.byteImage
  stackCanonical : ∀ i, i < 56 → canonical (address (stackBase s) i) = true
  stackReadable : ∀ i, i < 56 → readable (address (stackBase s) i)
  stackWritable : ∀ i, i < 48 → writable (address (stackBase s) i)
  clockCanonical : canonical s.regs.rsi = true
  clockReadable : ∀ i, i < 8 → readable (address s.regs.rsi i)
  connReadable : ∀ off ∈ [smoothOffset, varianceOffset, delayOffset, countOffset],
    canonical (s.regs.rdi + off) = true ∧ ∀ i, i < 8 → readable (address (s.regs.rdi + off) i)
  nextReadable : canonical (s.regs.rdi + nextOffset) = true ∧
    ∀ i, i < 8 → readable (address (s.regs.rdi + nextOffset) i)
  connWritable : ∀ off ∈ [phaseFirstOffset, previousUntilOffset],
    canonical (s.regs.rdi + off) = true ∧ ∀ i, i < 8 → writable (address (s.regs.rdi + off) i)
  ptoExtent : (ptoBase base).toNat + Quic.PTOPeriodUncapped.X86_64.byteImage.length ≤ 2^64
  ptoExecutable : ∀ i, i < Quic.PTOPeriodUncapped.X86_64.byteImage.length → executable (address (ptoBase base) i)
  ptoCanonical : ∀ i, i < Quic.PTOPeriodUncapped.X86_64.byteImage.length → canonical (address (ptoBase base) i) = true
  codeExtent : base.toNat + byteImage.length ≤ 2^64
  codeExecutable : ∀ i, i < byteImage.length → executable (address base i)
  codeCanonical : ∀ i, i < byteImage.length → canonical (address base i) = true
  codeConn : apart base byteImage.length s.regs.rdi connectionSize
  codeStack : apart base byteImage.length (stackBase s) 56
  ptoConn : apart (ptoBase base) Quic.PTOPeriodUncapped.X86_64.byteImage.length s.regs.rdi connectionSize
  ptoStack : apart (ptoBase base) Quic.PTOPeriodUncapped.X86_64.byteImage.length (stackBase s) 56

end Quic.PhaseStart.X86_64

namespace Quic.MaybeKeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.ExpandLabel.X86_64 (OS)
open Quic.HkdfExtract (within)

structure Entry (os : OS) (base : Val) (s : Cpu) : Prop extends Start base s where
  updateValid : canonical (updatePC base) = true
  timerValid : canonical (timerPC base) = true
  update : ∀ t : Cpu, t.regs.rsp = inner s → t.regs.rbx = s.regs.rbx →
    t.mem = s.mem.writeSize .q (inner s) (base+84) →
      Quic.KeyUpdate.X86_64.Resources os (updatePC base) t
  timer : ∀ t : Cpu, t.regs.rsp = inner s → t.regs.rdi = s.regs.rbx → t.regs.rsi = s.regs.r15+208 →
    (∀ a, ¬within (bottom s) 1864 a → ¬Quic.KeyUpdate.writable (pointers base s) a →
      t.mem.read a = s.mem.read a) →
    ∃ r w x, Quic.PhaseStart.X86_64.Resources (timerPC base) t r w x

end Quic.MaybeKeyUpdate.X86_64
