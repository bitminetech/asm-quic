import Expected.QuicReseedRISCV64Registered
import Proofs.QuicReseedRegistered
import Proofs.QuicReseedRISCV64Equal

noncomputable section
namespace Quic.Reseed.RISCV64
open Quic.Baseline Quic.Reseed.Registered
open Quic.TlsHash.RISCV64
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem baseline : Equal (requirements (registered)) := by
  apply implement
  · unfold Geometry
    decide +kernel
  · intro slide
    have h : shaPC (linkMap .linuxRV).entry = child .linuxRV := by
      decide +kernel
    change shaPC ((linkMap .linuxRV).entry + slide) = child .linuxRV + slide
    rw [← h]
    unfold shaPC
    ac_rfl
  · unfold Limits
    decide +kernel
  · intro s
    exact ⟨rfl,⟨rfl,rfl,rfl,rfl⟩⟩
  · intro base a b ea eb vis
    change Invocation at a b
    rcases a with ⟨p,a,ra⟩
    rcases b with ⟨q,b,rb⟩
    change p = q ∧ Public a b at vis
    obtain ⟨rfl,h⟩ := vis
    obtain ⟨pre,body,post,l,r⟩ := equal base p a b ra rb ea eb h
    exact ⟨(pre,body,post),l,r⟩

theorem linux_equal : LinuxExpected := baseline
#print axioms linux_equal

end Quic.Reseed.RISCV64
