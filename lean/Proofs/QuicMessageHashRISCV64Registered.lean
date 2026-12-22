import Expected.QuicMessageHashRISCV64Registered
import Proofs.QuicMessageHashRegistered
import Proofs.QuicMessageHashRISCV64Equal

noncomputable section
namespace Quic.MessageHash.RISCV64
open Quic.Baseline Quic.MessageHash.Registered
open Quic.TlsHash.RISCV64
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem baseline : Equal (requirements (registered)) := by
  apply implement
  · unfold Geometry Quic.TlsHash.Registered.Geometry
    decide +kernel
  · intro slide
    have h : hashPC (linkMap .linuxRV).entry = (Quic.TlsHash.Registered.linked .linuxRV).entry := by
      decide +kernel
    change hashPC ((linkMap .linuxRV).entry + slide) = (Quic.TlsHash.Registered.linked .linuxRV).entry + slide
    rw [← h]
    unfold hashPC
    ac_rfl
  · intro base s e
    change Invocation at s
    change Entry s.mapping base s.machine s.rights at e
    exact e.layout.2.2.2.2.2.2.2.1
  · intro n hn
    change 277 + (32 + Native.budget n) ≤ 610000
    unfold Native.budget
    split <;> omega
  · intro s
    exact ⟨rfl,⟨rfl,rfl,rfl,rfl⟩⟩
  · intro base a b ea eb vis
    change Invocation at a b
    rcases a with ⟨p,a,ra⟩
    rcases b with ⟨q,b,rb⟩
    change p = q ∧ Public p a b at vis
    obtain ⟨rfl,h⟩ := vis
    exact equal base p a b ra rb ea eb h

theorem linux_equal : LinuxExpected := baseline
#print axioms linux_equal

end Quic.MessageHash.RISCV64
