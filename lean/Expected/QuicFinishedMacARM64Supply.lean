import Expected.QuicFinishedMacARM64Stable
import Expected.QuicDeriveSecretARM64Invoke

namespace Quic.FinishedMac.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.Random (offset)
open Quic.HkdfExtract (within atByte)
open Crypto.HMACSHA256.ARM64 (programAt routineAddress shaAddress localBodies)

structure Images (os : OS) (b : Address) (s : State) (m : Memory) : Prop where
  codeEnd : b.toNat + 568 ≤ 2^64
  code : Quic.ExpandLabel.ARM64.HasImage (win os) b m
  codeFree : ∀ i < 568, free s (offset b i)
  copyExtent : (Quic.ExpandLabel.ARM64.copyPC b).toNat + 56 ≤ 2^64
  copyLoaded : Quic.Copy.ARM64.HasImage (Quic.ExpandLabel.ARM64.copyPC b) m
  copyFree : ∀ i < 56, free s (offset (Quic.ExpandLabel.ARM64.copyPC b) i)
  shaExtent : (shaAddress (Quic.ExpandLabel.ARM64.hmacPC (win os) b)).toNat + 896 ≤ 2^64
  shaLoaded : (Crypto.ARM64.Imported.program (shaAddress (Quic.ExpandLabel.ARM64.hmacPC (win os) b))).CodeLoaded m
  shaFree : ∀ p, within (shaAddress (Quic.ExpandLabel.ARM64.hmacPC (win os) b)) 896 p → free s p
  crypto : ∀ r ∈ localBodies, let pc := routineAddress (Quic.ExpandLabel.ARM64.hmacPC (win os) b) r
    pc.toNat + r.image.size ≤ 2^64 ∧ (programAt r pc).CodeLoaded m ∧
      ∀ i < r.image.size, free s (offset pc i)

structure Supply (os : OS) (base delta : Address) (s : State) : Prop where
  secretRead : Readable s.mem (reg s 0) 32
  labelRead : Readable s.mem (base+18087) 8
  digestRead : Readable s.mem (tls s+616) 32
  outputWrite : ∀ a, within (reg s 1) 32 a → s.mem.canWrite a 1 = true
  outputAligned : (reg s 1).toNat % 8 = 0
  loaded : ∀ m : Memory, (∀ a, m.perm a = s.mem.perm a) →
    (∀ a, stackFree s a → ¬within (tls s+616) 32 a → m.cells a = s.mem.cells a) →
    Images os (expandPC base) s m
  hash : ∀ t : State, t.pc = hashPC base → t.status = .Running → t.sp = work s →
    reg t 0 = tls s → (∀ a, t.mem.perm a = s.mem.perm a) →
    (∀ a, stackFree s a → t.mem.cells a = s.mem.cells a) → Native.Entry (hashPC base) delta t

end Quic.FinishedMac.ARM64
