import Expected.QuicTlsHashRISCV64Registered
import Proofs.QuicTlsHashRegistered
import Proofs.QuicTlsHashRISCV64Native

noncomputable section
namespace Quic.TlsHash.RISCV64
open Quic.Baseline Quic.TlsHash.Registered
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

theorem baseline : Equal (requirements (registered)) := by
  apply implement
  · unfold Geometry
    decide +kernel
  · intro slide
    have h : (target .current) (linked .linuxRV).entry = (linked .linuxRV).child := by
      decide +kernel
    change (target .current) ((linked .linuxRV).entry + slide) = (linked .linuxRV).child + slide
    rw [← h]
    unfold target
    ac_rfl
  · intro base s e
    change Invocation at s
    change Native.Entry s.mapping base s.machine s.rights at e
    exact e.layout.2.2.2.2.2.2.2.1
  · intro n hn
    change 32 + Native.budget n ≤ 610000
    unfold Native.budget
    split <;> omega
  · intro s
    exact ⟨rfl,⟨rfl,rfl,rfl,rfl⟩,rfl⟩
  · intro base a b ea eb vis
    change Invocation at a b
    rcases a with ⟨p,a,ra⟩
    rcases b with ⟨q,b,rb⟩
    change p = q ∧ PublicEquivalent a b ∧ Native.countAt p a = Native.countAt q b at vis
    obtain ⟨rfl,h,c⟩ := vis
    obtain ⟨pre,body,post,x,y⟩ := Native.equal base p a b ra rb ea eb h c
    exact ⟨(pre,body,post),x,y⟩

theorem linux_equal : LinuxExpected := baseline
#print axioms linux_equal

end Quic.TlsHash.RISCV64
