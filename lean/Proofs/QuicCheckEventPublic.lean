import Expected.QuicCheckEventBaseline
import Proofs.QuicCheckEventCorrect

namespace Quic.CheckEvent

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private theorem kind_control (r : Nat) (a b : Fields)
    (size : a 0 = b 0) (kind : a 8 = b 8)
    (same : control r a = control r b) (hr : 16 ≤ r)
    (hd : 16 ≤ (b 0).toNat ∧ (b 0).toNat % 8 = 0 ∧ (b 0).toNat ≤ r) :
    planK1 r a = planK1 r b := by
  simp only [control,hr,if_true,size,kind,hd.1,hd.2.1,hd.2.2,and_self,
    List.cons.injEq,true_and] at same
  simp only [planK1,planK2,planK3,planK4,planK5,planK6,planK7,kind]
  generalize (b 8).toNat = k at same ⊢
  match k with
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 0 | _+8 =>
    simp [planDatagram,planCount,planPayload,planDial,planPeer,planOpenSize,
      planWrite,planLength,planCloseSize,planCode,planBadCode,size] at same ⊢
    all_goals split <;> simp_all

theorem public_control {r : Nat} {a b : Fields} (same : control r a = control r b) :
    planRoom r a = planRoom r b := by
  by_cases hr : 16 ≤ r
  · have h := same
    simp only [control,hr,if_true,List.cons.injEq] at h
    have size := h.1
    simp only [planRoom,planSize,planAligned,planFits,size,if_pos hr]
    by_cases h1 : 16 ≤ (b 0).toNat
    · by_cases h2 : (b 0).toNat % 8 = 0
      · by_cases h3 : (b 0).toNat ≤ r
        · simp only [size,h1,h2,h3,and_self,if_true,List.cons.injEq] at h
          rw [kind_control r a b size h.2.1 same hr ⟨h1,h2,h3⟩]
        · simp [h3]
      · simp [h2]
    · simp [h1]
  · simp [planRoom,hr]

end Quic.CheckEvent
