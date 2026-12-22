import Expected.QuicRandomRISCV64Registered
import Proofs.QuicRandomRegistered
import Proofs.QuicRandomRISCV64Equal

noncomputable section
namespace Quic.Random.RISCV64
open Quic.Baseline Quic.Random.Registered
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
  · intro slide
    have h : (fun b => offset b copyOff) (linkMap .linuxRV).entry = (linkMap .linuxRV).copyEntry := by
      decide +kernel
    change (fun b => offset b copyOff) ((linkMap .linuxRV).entry + slide) = (linkMap .linuxRV).copyEntry + slide
    rw [← h]
    dsimp only [offset]
    ac_rfl
  · unfold Limits
    decide +kernel
  · intro s
    exact ⟨rfl,⟨rfl,rfl,rfl,rfl,rfl⟩⟩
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

end Quic.Random.RISCV64
