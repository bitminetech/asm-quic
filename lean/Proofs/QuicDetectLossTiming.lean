import Expected.QuicDetectLossDecisions
import Proofs.QuicDetectLossReset
import Proofs.QuicDetectLossArithmetic

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (readWord)

variable {p : Buffers} {mem : Bytes}

theorem timer_bounds (c : Nat) (x : Expected.Input) :
    c + 400 ≤ timerOffset c x ∧ timerOffset c x + 8 ≤ c + 1400 := by
  unfold timerOffset RecordGone.spaceOffset Quic.Space.offset
  repeat' split
  all_goals simp only [Space.PacketNumberSpace.index] <;> omega

theorem cleared_away (m : Bytes) (c : Nat) (x : Expected.Input) (i : Nat)
    (far : i+8 ≤ timerOffset c x ∨ timerOffset c x+8 ≤ i) :
    readWord (cleared m c x) i = readWord m i := by
  apply BitVec.eq_of_toNat_eq
  rw [StreamAdvance.wordNat,StreamAdvance.wordNat]
  apply StreamDropRx.readLE_agree
  intro j hj
  unfold cleared StreamLost.writeWord
  rw [if_neg (by omega)]

theorem Input.nowField (h : Input mem p) : Field p (p.state + 208) 208 :=
  ⟨rfl,Nat.le_trans (by decide : 208+8 ≤ 0+928) h.header.2,by decide⟩

theorem Input.clock (h : Input mem p) (valid : h.x.space ≤ 2) :
    readWord (cleared (stateBytes mem p) h.c h.x) 208 = BitVec.ofNat 64 h.x.now := by
  have range := timer_bounds h.c h.x
  rw [cleared_away _ _ _ _ (by omega),← (h.data valid).now,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem Input.latest (h : Input mem p) (valid : h.x.space ≤ 2) :
    readWord (cleared (stateBytes mem p) h.c h.x) (h.c+2256) = BitVec.ofNat 64 h.x.latestRTT := by
  have range := timer_bounds h.c h.x
  rw [cleared_away _ _ _ _ (by omega),← (h.data valid).latest,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem Input.smooth (h : Input mem p) (valid : h.x.space ≤ 2) :
    readWord (cleared (stateBytes mem p) h.c h.x) (h.c+2272) = BitVec.ofNat 64 h.x.smoothedRTT := by
  have range := timer_bounds h.c h.x
  rw [cleared_away _ _ _ _ (by omega),← (h.data valid).smooth,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem delay_split_word (x : Expected.Input) :
    delayW x = if (scaledW x).toNat < (maxW x).toNat then unset else wordMaximum (scaledW x) 1000 := rfl

theorem saturated (h : Input mem p) (valid : h.x.space ≤ 2)
    (carry : (scaledW h.x).toNat < (maxW h.x).toNat) :
    delayW h.x = unset ∧ cutoffW h.x = unset := by
  have delay := (delay_split_word h.x).trans (if_pos carry)
  refine ⟨delay,?_⟩
  have less : (clockW h.x).toNat < unset.toNat := by
    rw [clockW,BitVec.toNat_ofNat,unset_nat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (h.data valid).finite
  rw [cutoffW,delay,wordCutoff,if_neg (Nat.not_le.mpr less)]

end Quic.DetectLoss.Registered
