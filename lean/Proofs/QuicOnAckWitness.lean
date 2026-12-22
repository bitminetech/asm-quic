import Proofs.QuicOnAckBatch
import Proofs.QuicOnAckExampleData
import Expected.QuicOnAckExamples

namespace Quic.OnAck.Registered.Example
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.RangesAdd (readWord)

set_option maxRecDepth 50000
set_option maxHeartbeats 300000

theorem sameRead {m u : Bytes} (h : RecordGone.Same 8192 m u) (i : Nat) (ok : i+8 ≤ 8192) :
    readWord m i = readWord u i := by
  apply BitVec.eq_of_toNat_eq
  rw [StreamAdvance.wordNat,StreamAdvance.wordNat]
  exact Quic.StreamDropRx.readLE_agree fun j hj => h _ (by omega)

def freshData (p : Profile) (s : Bool) :
    DetectInput p (layout p) detector (batch .fresh).ring (active .fresh s) := by
  intro u matchBytes
  have same := sameRead (m := u) (u := arenaBytes (layout .linuxRV) (active .fresh s)) matchBytes
  refine ⟨⟨?_,?_,by decide +kernel,?_,?_,?_,?_,fun h => False.elim (h rfl),.nil,by simp [detector]⟩,
    fun h => False.elim (h rfl),?_⟩
  all_goals try
    rw [same _ (by first | decide +kernel | simp only [layout,detector];decide +kernel)]
    cases s <;> simp only [layout,detector] <;> decide +kernel
  intro i m slot _ idx
  change ([] : List DetectLoss.Expected.Slot)[i]? = some slot at idx
  simp at idx

theorem evidence (p : Profile) (j : Mode) (s : Bool) :
    (batch j).evidence (layout p) (mem j s) =
      match j with
      | .empty | .duplicate => ⟨0,none⟩
      | .handshake => ⟨8,none⟩
      | .fresh => ⟨5,some 0⟩ := by
  rw [show (batch j).evidence (layout p) (mem j s) =
    (batch j).evidence (layout .linuxRV) (mem j s) from rfl]
  cases j <;> cases s <;> decide +kernel

theorem valid (p : Profile) (j : Mode) (s : Bool) : (batch j).Valid p (layout p) (mem j s) detector := by
  refine ⟨arguments p j s,fun _ => ⟨Nat.le_refl _,?_,?_,pairs p j s,table p j s,slots p j s,?_⟩⟩
  · cases j <;> rfl
  · cases j <;> rfl
  intro u prior
  have eq : u = active j s := by cases prior; rfl
  subst u
  rw [evidence]
  intro yes
  cases j
  · exact False.elim (yes rfl)
  · exact False.elim (yes rfl)
  · exact False.elim (yes rfl)
  · refine ⟨by decide,rfl,?_⟩
    have skip (now : Address) : timing ⟨5,some 0⟩ now = .skip := by
      unfold timing
      rw [if_pos (by decide)]
    rw [measured,skip,Timing.apply]
    · exact ⟨freshData p s⟩
    · simp

theorem sample (p : Profile) (j : Mode) (s : Bool) {count flags : Address}
    (num : (batch j).q.count = count)
    (mask : ((batch j).evidence (layout .linuxRV) (mem j s)).flags = flags) :
    ExampleAt p (if s then 47 else 24) count flags := by
  obtain ⟨edge,resolved,placed,geo⟩ := linked p
  refine ⟨_,_,_,_,_,_,_,edge,rfl,rfl,resolved,placed,geo,valid p j s,?_,num,mask⟩
  change mem j s (0x1000000+1504) = _
  cases j <;> cases s <;> decide +kernel

theorem examples (p : Profile) : Examples p := by
  intro s
  refine ⟨sample p .empty s rfl ?_,sample p .duplicate s rfl ?_,
    sample p .handshake s rfl ?_,sample p .fresh s rfl ?_⟩
  all_goals rw [evidence]

end Quic.OnAck.Registered.Example
