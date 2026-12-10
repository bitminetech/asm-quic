import Models.QuicPut16X86_64
import Reference.QuicPut16

namespace Quic.Put16.X86_64
open X86

/-- Intermediate fetched-call statement; this is not the full equal baseline. -/
def ScopedExpected : Prop := ∀ (s : Cpu) (base : Val) (_live : s.ms = none)
    (_image : memoryImage base s.mem = bytes) (_ip : s.rip = base)
    (_codeDisjoint : ∀ i j, i < bytes.length → j < 2 →
      base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j)
    (_stackDisjoint : ∀ i j, i < 8 → j < 2 →
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j)
    (_target : canonical (s.mem.readSize .q s.regs.rsp) = true),
    ∃ final, runFetched base s 5 = some final ∧
      final.mem = (s.mem.write s.regs.rsi (s.mem.read (s.regs.rdi + 1))).write
        (s.regs.rsi + 1) (s.mem.read s.regs.rdi) ∧
      final.rip = s.mem.readSize .q s.regs.rsp ∧
      final.regs.rsp = s.regs.rsp + 8 ∧ final.regs.rax = 0 ∧ final.ms = none ∧
      (Quic.Put16.reference (UInt64.ofNat (s.mem.readSize .q s.regs.rdi).toNat)).toList =
        [UInt8.ofNat (s.mem.read (s.regs.rdi + 1)).toNat, UInt8.ofNat (s.mem.read s.regs.rdi).toNat]

end Quic.Put16.X86_64
