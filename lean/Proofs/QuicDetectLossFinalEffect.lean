import Proofs.QuicDetectLossFinalWords

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (readWord)

set_option maxHeartbeats 750000
set_option maxRecDepth 16000

open Quic.StreamLost (writeWord)
variable {p : Buffers} {mem m out : Bytes} {a : Input mem p}

def triple (m : Bytes) (i j k : Nat) (u v w : Address) :=
  writeWord (writeWord (writeWord m i u) j v) k w

private theorem read_store (m : Bytes) (c i j : Nat) (v : Address)
    (ai : i % 8 = 0) (aj : j % 8 = 0) :
    readWord (writeWord m (c+j) v) (c+i) = if i = j then v else readWord m (c+i) := by
  split
  · subst i
    apply BitVec.eq_of_toNat_eq
    rw [RecordGone.Registered.sameWrite]
    exact written_timer m _ v.toNat v.isLt
  · apply BitVec.eq_of_toNat_eq
    rw [StreamAdvance.wordNat,StreamAdvance.wordNat]
    apply StreamDropRx.readLE_agree
    intro k hk
    unfold writeWord
    rw [if_neg (by omega)]

private theorem three_other {i j k : Nat} {u v w : Address}
    (h : View p out (triple m i j k u v w)) {b : Nat} (fit : b < p.extent)
    (di : b < i ∨ i+8 ≤ b) (dj : b < j ∨ j+8 ≤ b) (dk : b < k ∨ k+8 ≤ b) :
    out b = m b := by
  rw [h b fit]
  unfold triple writeWord
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]

def ccResult (m : Bytes) (c : Nat) (x : Expected.Input) :=
  let old := congestion m c
  if CCLost.newEpoch old (lossWord x) then
    let r := CCLost.transition old (lossWord x) (clockW x)
    triple m (c+2248) (c+2240) (c+2232) r.recovery r.threshold r.window
  else m

def pcResult (m : Bytes) (c : Nat) (x : Expected.Input) :=
  let old := recovery m c
  if old.duration < (spanWord x).toNat then
    triple m (c+2232) (c+2248) (c+2264) 2400 0 old.latestRTT
  else m

theorem cc_effect (nz : lastLoss a.x ≠ 0) (h : View p out (ccResult m a.c a.x)) :
    CongestionEffect p.extent a.c a.x m out := by
  have fit := a.full.2
  rw [CongestionEffect,if_neg nz]
  change congestion out a.c = CCLost.transition (congestion m a.c) (lossWord a.x) (clockW a.x) ∧ _
  unfold ccResult at h
  dsimp only at h
  split at h
  · constructor
    · let r := CCLost.transition (congestion m a.c) (lossWord a.x) (clockW a.x)
      change congestion out a.c = r
      rw [congestion,h.word (i := a.c+2248) (by omega),h.word (i := a.c+2232) (by omega),
        h.word (i := a.c+2240) (by omega)]
      simp (disch := decide) only [triple,read_store]
      <;> rfl
    · intro b hb far
      exact three_other h hb (far _ (by simp)) (far _ (by simp)) (far _ (by simp))
  · rename_i old
    rw [CCLost.transition,if_neg old]
    constructor
    · unfold congestion
      rw [h.word (i := a.c+2248) (by omega),h.word (i := a.c+2232) (by omega),
        h.word (i := a.c+2240) (by omega)]
    · exact fun i hi _ => h i hi

theorem pc_effect (nz : span a.x ≠ 0) (h : View p out (pcResult m a.c a.x)) :
    PersistentEffect p.extent a.c a.x m out := by
  have fit := a.full.2
  rw [PersistentEffect,if_neg nz]
  change recovery out a.c = PersistentCongestion.transition (recovery m a.c) (spanWord a.x) ∧ _
  unfold pcResult at h
  dsimp only at h
  unfold PersistentCongestion.transition
  split
  · rename_i yes
    rw [if_pos yes] at h
    constructor
    · unfold recovery PersistentCongestion.RecoveryState.collapse
      simp (disch := omega) only [h.word]
      simp (disch := decide) only [triple,read_store]
      <;> rfl
    · intro b hb far
      exact three_other h hb (far _ (by simp)) (far _ (by simp)) (far _ (by simp))
  · rename_i no
    rw [if_neg no] at h
    constructor
    · unfold recovery
      simp (disch := omega) only [h.word]
    · exact fun i hi _ => h i hi

end Quic.DetectLoss.Registered
