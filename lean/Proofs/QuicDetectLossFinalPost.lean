import Proofs.QuicDetectLossFinalEffect

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (readWord)

variable {p : Buffers} {mem m out : Bytes} {a : Input mem p}

theorem CongestionEffect.stable {x : Expected.Input} {c : Nat}
    (h : CongestionEffect p.extent c x m out) {i : Nat} (hi : i+8 ≤ p.extent)
    (far : i+8 ≤ c+2232 ∨ c+2256 ≤ i) :
    readWord out i = readWord m i := by
  unfold CongestionEffect at h
  split at h
  · exact View.word (p := p) h hi
  · apply BitVec.eq_of_toNat_eq
    rw [StreamAdvance.wordNat,StreamAdvance.wordNat]
    apply StreamDropRx.readLE_agree
    intro j hj
    apply h.2 _ (by omega)
    intro k mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    omega

theorem PersistentEffect.timer (h : PersistentEffect p.extent a.c a.x m out) :
    readWord out (timerOffset a.c a.x) = readWord m (timerOffset a.c a.x) := by
  have fit : timerOffset a.c a.x + 8 ≤ p.extent := (a.spaceField 56 (by decide) (by decide)).fit
  unfold PersistentEffect at h
  split at h
  · exact View.word (p := p) h fit
  · have time := timer_bounds a.c a.x
    apply BitVec.eq_of_toNat_eq
    rw [StreamAdvance.wordNat,StreamAdvance.wordNat]
    apply StreamDropRx.readLE_agree
    intro j hj
    apply h.2 _ (by omega)
    intro k mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    omega

def Reduced (a : Input mem p) (m : Bytes) : Prop :=
  ∃ scanned, Progress p.extent a.c a.x (stateBytes mem p) a.x.occupied.length scanned ∧
    CongestionEffect p.extent a.c a.x scanned m

theorem Reduced.reframe (h : Reduced a m) (v : View p out m) : Reduced a out := by
  obtain ⟨scanned,scan,cc⟩ := h
  refine ⟨scanned,scan,?_⟩
  unfold CongestionEffect at *
  split at cc <;> rename_i eq
  · rw [if_pos eq]
    exact v.trans cc
  · rw [if_neg eq]
    have fit := a.full.2
    refine ⟨Eq.trans ?_ cc.1,fun i hi far => (v i hi).trans (cc.2 i hi far)⟩
    unfold congestion
    simp (disch := omega) only [v.word]

theorem Reduced.sample (h : Reduced a m) (valid : a.x.space ≤ 2) :
    readWord m (a.c+2288) = firstSample a.x.firstRTT := by
  obtain ⟨scanned,prog,cc⟩ := h
  have fit := a.full.2
  exact (CongestionEffect.stable (p := p) cc (by omega) (by omega)).trans
    (Progress.sampleAtEnd (a := a) prog valid)

theorem Reduced.finish (h : Reduced a m) (valid : a.x.space ≤ 2) (ack : a.x.largestAcked ≠ none)
    (pc : PersistentEffect p.extent a.c a.x m out) :
    Effect p.extent a.c a.x (stateBytes mem p) out := by
  obtain ⟨scanned,prog,cc⟩ := h
  rw [Effect,if_pos valid,if_neg ack]
  refine ⟨scanned,m,prog,cc,pc,?_⟩
  have fit : timerOffset a.c a.x + 8 ≤ p.extent := (a.spaceField 56 (by decide) (by decide)).fit
  have time := timer_bounds a.c a.x
  rw [PersistentEffect.timer (a := a) pc,CongestionEffect.stable (p := p) cc fit (by omega),
    Progress.timer (a := a) prog valid,deadline,prefix_complete]

end Quic.DetectLoss.Registered
