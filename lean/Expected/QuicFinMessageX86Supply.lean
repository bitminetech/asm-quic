import Expected.QuicFinMessageX86Entry

namespace Quic.FinMessage.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HkdfExtract (atByte within)

structure Supply (os : OS) (link : LinkProfile) (base : Val) (s : Cpu) : Prop where
  codeEnd : (macPC base).toNat + 261 ≤ 2^64
  code : readsImage s.mem.read (macPC base) (Quic.FinishedMac.Registered.x86Image (win os))
  codeSeparate : ∀ i < 261, free s (atByte (macPC base) i)
  codeValid : ∀ i < 261, canonical (atByte (macPC base) i) = true
  resources : ∀ t : Cpu, t.regs.rsp = s.regs.rsp-96 → t.regs.rbp = s.regs.rbp →
    t.regs.rdi = s.regs.rsi → t.regs.rsi = s.regs.rdi+4 →
    Before (bottom s) 1920 (pointers base s) s.mem.read t.mem.read →
    Quic.FinishedMac.X86_64.Supply os link (macPC base) t

end Quic.FinMessage.X86_64
