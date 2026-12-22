import Reference.QuicSendVN
import Proofs.QuicRandomReference

namespace Quic.SendVN

variable {x : Input}

theorem packet_length (d s : List UInt8) (b : UInt8) :
    (packet d s b).length = packetSize d.length s.length := by
  simp [packet,packetSize]
  omega

theorem size_bounds (h : Admitted x) :
    80 ≤ (request x).size ∧ (request x).size ≤ 120 ∧ (request x).size % 8 = 0 ∧
    64 + packetSize x.dcid.length x.scid.length ≤ (request x).size ∧
    (request x).size < 72 + packetSize x.dcid.length x.scid.length := by
  have := h.1
  have := h.2.1
  simp only [request,actionSize,packetSize]
  omega

theorem action_admitted (h : Admitted x) : Quic.Action.Admitted x.extent x.count (request x) :=
  ⟨h.2.2.2.2.1,h.2.2.2.2.2,Nat.le_trans (by decide : 16 ≤ 80) (size_bounds h).1,
    (size_bounds h).2.2.1⟩

theorem word_length (n : Nat) : (word n).length = 8 := by
  simp [word,Quic.Random.little]

theorem action_length (h : Admitted x) (b : UInt8) :
    (action x b).length = (request x).size := by
  have := (size_bounds h).2.2.2.1
  simp only [action,List.length_append,List.length_replicate,word_length,packet_length,h.2.2.1]
  omega

def Fits (x : Input) := 24 + x.count + (request x).size ≤ x.extent

theorem declined (small : ¬ Fits x) : reference x = ⟨x.count,x.counter,[]⟩ := by
  unfold Fits at small
  simp [reference,Quic.Action.append,Quic.Action.listHeader,small]

theorem accepted (fit : Fits x) :
    reference x = ⟨x.count + (request x).size,x.counter+1,
      action x ((Quic.Random.draw x.key x.counter 1).1.headD 0)⟩ := by
  have next : (Quic.Random.draw x.key x.counter 1).2 = x.counter+1 :=
    (Quic.Random.exactDraw _ _ _).2
  unfold Fits at fit
  simp [reference,Quic.Action.append,Quic.Action.listHeader,fit,next]

theorem bounded (h : Admitted x) :
    24 + (reference x).count ≤ x.extent ∧ (reference x).count % 8 = 0 ∧
    (reference x).count = x.count + (reference x).appended.length ∧
    (reference x).appended.length ≤ 120 := by
  obtain ⟨_,upper,aligned,_⟩ := size_bounds h
  obtain ⟨space,count⟩ := h.2.2.2.2
  by_cases fit : Fits x
  · rw [accepted fit]
    simp only [action_length h]
    unfold Fits at fit
    refine ⟨by omega,?_,trivial,upper⟩
    rw [Nat.add_mod,count,aligned]
  · rw [declined fit]
    simp [space,count]

#print axioms bounded
end Quic.SendVN
