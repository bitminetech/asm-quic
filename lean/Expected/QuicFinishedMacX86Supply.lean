import Expected.QuicFinishedMacX86Resources
namespace Quic.FinishedMac.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HkdfExtract (atByte within)

structure Supply (os : OS) (link : LinkProfile) (base : Val) (s : Cpu) : Prop
    extends Resources os link base s where
  copyLoaded : Quic.Copy.X86_64.HasImage (copyPC base) s.mem
  copySeparate : ∀ i < 11, free s (atByte (copyPC base) i)
  area : Quic.HkdfExtract.X86_64.Area (hmacPC (win os) base) (atByte (bottom s) 592) s.regs.rsi
  crypto : ∀ m : Mem, (∀ a, ¬within (bottom s) 1824 a → ¬within (s.regs.rbp+616) 32 a →
    m.read a = s.mem.read a) → Quic.HkdfExtract.X86_64.Images (hmacPC (win os) base) m

end Quic.FinishedMac.X86_64
