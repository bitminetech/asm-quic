import Expected.QuicOnLossTimerDetectorData
import Proofs.QuicDetectLossScanRead
import Proofs.QuicDetectLossFinalPost

namespace Quic.DetectLoss.Registered
open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (readWord)

variable {p : Buffers} {mem m out : Bytes} {a : Input mem p}

theorem PersistentEffect.beforeWindow {x : Expected.Input} {c : Nat}
    (h : PersistentEffect p.extent c x m out) {i : Nat} (hi : i+8 ≤ p.extent)
    (far : i+8 ≤ c+2232) : readWord out i = readWord m i := by
  unfold PersistentEffect at h
  split at h
  · exact View.word (p := p) h hi
  · apply BitVec.eq_of_toNat_eq
    rw [StreamAdvance.wordNat,StreamAdvance.wordNat]
    apply StreamDropRx.readLE_agree
    intro j hj
    apply h.2 _ (by omega)
    intro k member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    omega

theorem Effect.ringWord (h : Effect p.extent a.c a.x (stateBytes mem p) out)
    (valid : a.x.space ≤ 2) (i : Nat) (lo : a.c+2192 ≤ i) (hi : i+8 ≤ a.c+2224) :
    readWord out i = readWord (stateBytes mem p) i := by
  have fit : i+8 ≤ p.extent := by have := a.full.2;omega
  unfold Effect at h
  rw [if_pos valid] at h
  split at h
  · have start : Progress p.extent a.c a.x (stateBytes mem p) 0 out := .reset h
    exact (Progress.stable (a := a) start valid).field valid i (by omega)
  · obtain ⟨scanned,reduced,scan,cc,pc,_⟩ := h
    exact (pc.beforeWindow (p := p) fit (by omega)).trans
      ((cc.stable (p := p) fit (by omega)).trans
        ((Progress.stable (a := a) scan valid).field valid i (by omega)))

end Quic.DetectLoss.Registered
