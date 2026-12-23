import Proofs.QuicHkdfExtractDelta
import Proofs.QuicInitialDeriveAllocation
import Proofs.QuicInitialInstallMemory

namespace Quic.InitialInstall
open Quic.HkdfExtract (Addr within atByte Stack)
open Quic.InitialDerive (inStack)
open Quic.DeriveKeys (subspan)
variable {lo : Addr} {n i depth : Nat} {p : Args}

theorem Buffers.childArea (g : Buffers lo n p) (s : Stack lo n)
    (le : depth ≤ i) (fit : i+96 ≤ n) :
    Quic.InitialDerive.Buffers lo depth (child p (atByte lo i)) := by
  refine ⟨⟨g.cid.bound,fun a h => subspan (by omega) (g.cid.apart a h)⟩,
    ⟨s.segment (by omega) fit,?_⟩,
    ⟨g.pool.bound,fun a h => subspan (by omega) (g.pool.apart a h)⟩,?_⟩
  · intro a hit
    change within (atByte lo i) 96 a at hit
    rw [within,s.index (by omega)] at hit
    unfold within
    omega
  · intro a hit
    have w := inStack s fit a hit
    exact ⟨fun h => g.pool.apart a h w,fun h => g.cid.apart a h w⟩

end Quic.InitialInstall
