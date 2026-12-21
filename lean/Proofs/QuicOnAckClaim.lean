import Expected.QuicOnAckMachine
import Proofs.QuicOnAckWitness
import Proofs.QuicOnAckAccount
import Proofs.QuicPut24Contract

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

set_option maxHeartbeats 4000000
set_option maxRecDepth 50000

variable {p : Profile} (m : Machine p)

structure Final (g : m.Guest) (t : m.CPU) : Prop where
  geometry : Geometry p (m.buffers g)
  path : ∃ es, m.checked g es t ∧ m.count es ≤ (m.batch g).budget p (m.buffers g) (m.detector g)
  abi : m.abi g t
  status : m.status t = some 0
  delivery : Delivery p (m.buffers g) (m.batch g) (m.detector g) (before m g) (m.memory g t)
  limits : (m.batch g).Valid p (m.buffers g) (before m g) (m.detector g) ∧
    ((m.batch g).q.count ≠ 0 → (m.batch g).Accounting (m.buffers g) (before m g))
  keep : ∀ v, untouched p (m.buffers g) v → m.memory g t v.toNat = before m g v.toNat

theorem implements (calls : m.callees) (progress : FirstReturn m)
    (post : Across m (Final m)) (trace : Agrees m id) : Equal (requirements m) := by
  have acc : Covered m := fun l g t e h =>
    ⟨(post l g t e h).geometry,(post l g t e h).path⟩
  have abi : Across m m.abi := fun l g t e h => (post l g t e h).abi
  have ref : Results m := fun l g t e h => ⟨(post l g t e h).status,(post l g t e h).delivery⟩
  have room : Limits m := fun l g t e h => (post l g t e h).limits
  have protect : Frame m := fun l g t e h => (post l g t e h).keep
  have timing : ∀ price : m.Trace → Nat, Agrees m price := by
    intro price l g t k h u e r f s vis
    obtain ⟨es,fs,left,right,code,same⟩ := trace l g t k h u e r f s vis
    exact ⟨es,fs,left,right,code,congrArg price same⟩
  have footprint := And.intro protect acc
  have execution := And.intro progress acc
  have disclosure := And.intro ref (And.intro protect trace)
  exact ⟨ref,room,ref,⟨protect,ref⟩,ref,⟨ref,room⟩,footprint,⟨ref,protect⟩,
    ⟨execution,acc⟩,acc,acc,room,acc,⟨calls,acc,Example.examples p⟩,⟨Quic.Put24.Contract.direct_target_after_slide _,abi⟩,
    ⟨footprint,acc⟩,acc,execution,⟨execution,acc⟩,disclosure,trace,trace,timing,disclosure,timing,
    acc,⟨ref,acc⟩,acc,acc⟩

end Quic.OnAck.Registered
