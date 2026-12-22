import Expected.QuicSendVNRISCV64Registered
import Proofs.QuicSendVNRegistered
import Proofs.QuicSendVNRISCV64Equal

noncomputable section
namespace Quic.SendVN.RISCV64
open Quic.Baseline Quic.SendVN.Registered
open Quic.TlsHash.RISCV64
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem baseline : Equal (requirements (registered)) := by
  apply implement
  · unfold PlacementOK
    decide +kernel
  · intro slide
    have h : shaPC (linkMap .linuxRV).entry = child .linuxRV := by
      decide +kernel
    change shaPC ((linkMap .linuxRV).entry + slide) = child .linuxRV + slide
    rw [← h]
    unfold shaPC Quic.Random.RISCV64.shaPC randomPC
    simp only [BitVec.sub_eq_add_neg]
    ac_rfl
  · intro slide
    have h : (fun b => offset b copyOff) (linkMap .linuxRV).entry = (linkMap .linuxRV).copyEntry := by
      decide +kernel
    change (fun b => offset b copyOff) ((linkMap .linuxRV).entry + slide) = (linkMap .linuxRV).copyEntry + slide
    rw [← h]
    dsimp only [offset]
    ac_rfl
  · intro slide
    have h : randomPC (linkMap .linuxRV).entry = (linkMap .linuxRV).randomEntry := by
      decide +kernel
    change randomPC ((linkMap .linuxRV).entry + slide) = (linkMap .linuxRV).randomEntry + slide
    rw [← h]
    unfold randomPC
    simp only [BitVec.sub_eq_add_neg]
    ac_rfl
  · intro slide
    have h : actionPC (linkMap .linuxRV).entry = (linkMap .linuxRV).actionEntry := by
      decide +kernel
    change actionPC ((linkMap .linuxRV).entry + slide) = (linkMap .linuxRV).actionEntry + slide
    rw [← h]
    unfold actionPC
    simp only [BitVec.sub_eq_add_neg]
    ac_rfl
  · unfold Limits
    decide +kernel
  · intro s
    exact ⟨rfl,⟨rfl,rfl,rfl,rfl⟩⟩
  · intro base a b ea eb vis
    change Invocation at a b
    rcases a with ⟨p,a,ra⟩
    rcases b with ⟨q,b,rb⟩
    change p = q ∧ Public p a b at vis
    obtain ⟨rfl,h⟩ := vis
    obtain ⟨pre,body,post,l,r⟩ := equal base p a b ra rb ea eb h
    exact ⟨(pre,body,post),l,r⟩

theorem linux_equal : LinuxExpected := baseline
#print axioms linux_equal

end Quic.SendVN.RISCV64
