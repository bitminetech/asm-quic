import Expected.QuicEqualARM64
import Expected.QuicOnFinARM64Entry
import Expected.QuicFinMessageARM64Invoke

namespace Quic.OnFin.ARM64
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
  eqLoaded : ∀ m : Memory, (∀ a, m.perm a = s.mem.perm a) →
    (∀ a, stackFree s a → m.cells a = s.mem.cells a) → Quic.Equal.ARM64.HasImage (equalPC base) m
  eqFree : ∀ i < 68, stackFree s (offset (equalPC base) i)
  loaded : ∀ m : Memory, (∀ a, m.perm a = s.mem.perm a) →
    (∀ a, free s a → m.cells a = s.mem.cells a) → Images os (macPC base) s m
  resources : ∀ t : State, t.sp = s.sp-176 → reg t 20 = tls s →
    reg t 0 = reg s 2 → reg t 1 = s.sp-176 →
    (∀ a, t.mem.perm a = s.mem.perm a) →
    (∀ a, stackFree s a → t.mem.cells a = s.mem.cells a) →
    Quic.FinishedMac.ARM64.Supply os (macPC base) delta t

end Quic.OnFin.ARM64
