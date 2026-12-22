import Expected.QuicFinishedMacX86Entry
import Expected.QuicDeriveSecretX86Invoke

namespace Quic.FinishedMac.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HkdfExtract (atByte within)

namespace Resource
open Quic.ExpandLabel.X86_64
open Quic.ExpandLabel.Registered

structure Expand (os : OS) (base : Val) (s : Cpu) : Prop where
  codeEnd : base.toNat + 530 ≤ 2^64
  code : readsImage s.mem.read base (x86Image (Quic.ExpandLabel.X86_64.win os))
  codeSeparate : ∀ i < 530, Quic.ExpandLabel.X86_64.free s (atByte base i)
  codeValid : ∀ i < 530, canonical (atByte base i) = true
  area : Area (Quic.ExpandLabel.X86_64.hmacPC (Quic.ExpandLabel.X86_64.win os) base) (Quic.ExpandLabel.X86_64.bottom s)
  secretValid : ∀ i < 32, canonical (atByte s.regs.rdi i) = true
  labelValid : ∀ i < s.regs.rdx.toNat, canonical (atByte s.regs.rsi i) = true
  contextValid : ∀ i < s.regs.r8.toNat, canonical (atByte s.regs.rcx i) = true
  dstValid : ∀ i < s.regs.r9.toNat, canonical (atByte s.regs.r10 i) = true
  copyEnd : (Quic.ExpandLabel.X86_64.copyPC base).toNat + 11 ≤ 2^64
  copyLoaded : Quic.Copy.X86_64.HasImage (Quic.ExpandLabel.X86_64.copyPC base) s.mem
  copySeparate : ∀ i < 11, Quic.ExpandLabel.X86_64.free s (atByte (Quic.ExpandLabel.X86_64.copyPC base) i) ∧ canonical (atByte (Quic.ExpandLabel.X86_64.copyPC base) i) = true
  bodiesFree : ∀ r ∈ Crypto.HMACSHA256.X86_64.localBodies, ∀ i < r.image.size,
    Quic.ExpandLabel.X86_64.free s (atByte (Crypto.HMACSHA256.X86_64.routineAddress (Quic.ExpandLabel.X86_64.hmacPC (Quic.ExpandLabel.X86_64.win os) base) r) i)
  shaFree : ∀ i < Crypto.X86_64.image.size,
    Quic.ExpandLabel.X86_64.free s (atByte (Crypto.HMACSHA256.X86_64.shaAddress (Quic.ExpandLabel.X86_64.hmacPC (Quic.ExpandLabel.X86_64.win os) base)) i)
  crypto : Quic.HkdfExtract.X86_64.Images (Quic.ExpandLabel.X86_64.hmacPC (Quic.ExpandLabel.X86_64.win os) base) s.mem

end Resource

structure Hash (link : LinkProfile) (base : Val) (s : Cpu) : Prop where
  imageLoaded : memoryBytes s.mem base (image link).length = image link
  targetCanonical : canonical (target link base) = true
  transcriptSeparate : s.regs.rsp.toNat + 8 ≤ (s.regs.rdi + 704).toNat ∨
    (s.regs.rdi + 704).toNat + 7464 ≤ s.regs.rsp.toNat - 600
  digestSeparate : s.regs.rsp.toNat + 8 ≤ (s.regs.rdi + 616).toNat ∨
    (s.regs.rdi + 616).toNat + 32 ≤ s.regs.rsp.toNat - 600
  codeSeparate : ∀ i < (image link).length,
    outside (base + BitVec.ofNat 64 i) (s.regs.rsp.toNat - 600) 608 ∧
    outside (base + BitVec.ofNat 64 i) (s.regs.rdi + 616).toNat 32
  resume : canonical (base + 33) = true
  callerEnd : base.toNat + (image link).length ≤ 2^64
  shaLoaded : Crypto.X86_64.ImageLoaded (target link base) s.mem
  shaEnd : (target link base).toNat + Crypto.X86_64.image.size ≤ 2^64
  shaCanonical : ∀ p, Native.inside p (target link base) Crypto.X86_64.image.size → canonical p = true
  shaSeparate : ∀ p, Native.inside p (target link base) Crypto.X86_64.image.size →
    outside p (s.regs.rsp.toNat - 600) 608 ∧ outside p (s.regs.rdi + 616).toNat 32
  mapped : ∀ p, Native.inside p base (image link).length ∨ Native.inside p s.regs.rdi 8168 ∨
    Native.inside p (s.regs.rsp - 600) 608 → canonical p = true

structure Resources (os : OS) (link : LinkProfile) (base : Val) (s : Cpu) : Prop where
  first : canonical (expandPC base) = true
  second : canonical (hashPC base) = true
  third : canonical (copyPC base) = true
  fourth : canonical (hmacPC (win os) base) = true
  expand : ∀ t : Cpu, t.regs.rsp = atByte (bottom s) 1432 →
    Quic.ExpandLabel.X86_64.pointers t = expandArgs (pointers base s) →
    Outside (bottom s) 1824 s.mem.read t.mem.read → Resource.Expand os (expandPC base) t
  hash : ∀ t : Cpu, t.regs.rsp = atByte (bottom s) 1432 → t.regs.rdi = s.regs.rbp →
    Outside (bottom s) 1824 s.mem.read t.mem.read → Hash link (hashPC base) t

end Quic.FinishedMac.X86_64
