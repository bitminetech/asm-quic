import Expected.QuicFinMessageARM64Entry
import Expected.QuicFinMessageARM64Invoke

namespace Quic.FinMessage.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline
open Quic.HkdfExtract (within)

structure Images (os : OS) (b : Address) (s : State) (m : Memory) : Prop where
  codeEnd : b.toNat + 308 ≤ 2^64
  code : Quic.FinishedMac.ARM64.HasImage (win os) b m
  codeFree : ∀ i < 308, free s (offset b i)
  copyExtent : (Quic.FinishedMac.ARM64.copyPC b).toNat + 56 ≤ 2^64
  copyLoaded : Quic.Copy.ARM64.HasImage (Quic.FinishedMac.ARM64.copyPC b) m
  copyFree : ∀ i < 56, free s (offset (Quic.FinishedMac.ARM64.copyPC b) i)

structure Supply (os : OS) (base delta : Address) (s : State) : Prop where
  loaded : ∀ m : Memory, (∀ a, m.perm a = s.mem.perm a) →
    (∀ a, free s a → m.cells a = s.mem.cells a) → Images os (macPC base) s m
  resources : ∀ t : State, t.sp = stack s → reg t 20 = tls s →
    reg t 0 = reg s 1 → reg t 1 = reg s 0+4 →
    (∀ a, t.mem.perm a = s.mem.perm a) →
    (∀ a, stackFree s a → ¬within (reg s 0) 4 a → t.mem.cells a = s.mem.cells a) →
    Quic.FinishedMac.ARM64.Supply os (macPC base) delta t

end Quic.FinMessage.ARM64
