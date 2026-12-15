import Expected.QuicHistoryReserveContract
import Proofs.QuicHeapAllocRebuild
import Proofs.QuicHistoryReserveReference
import Proofs.QuicHistoryReserveLoops

namespace Quic.HistoryReserve.Registered
open Quic.HeapAlloc
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

variable {a : Input} {base want order : Nat}


attribute [local irreducible] readLE
variable {b : Buffers}

def Resolves (l : Layout a) (s : Phase) (ps : List Part) :=
  ∃ k r, Outcome l k r ∧ Walk l s a.readByte ps (.returned r.status) r.bytes

theorem enoughWalk (l : Layout a) (small : a.requestSlots ≤ a.heap.bytes)
    (tight : pressure a) (fits : ¬ needsReplacement a) :
    Resolves l .count (.count :: ((geometry l).transfer (payload a.historyBlock) ++ [.success])) := by
  obtain ⟨bound,_,_⟩ := oldBounds l
  have sz := l.admitted.1
  have run := transferWalk (c := a.history.capacity) l (inPlace l) (by omega) (by omega)
  rw [if_pos rfl] at run
  exact ⟨_,_,compactedOutcome l tight fits,.step (.keep small fits) (run.append (.one .success))⟩

theorem growWalk (l : Layout a) (small : a.requestSlots ≤ a.heap.bytes)
    (need : needsReplacement a) (ok : selection l.resources = some (want,order,base)) :
    Resolves l .count ([.count,.allocate,.returned] ++
      ((geometry l).transfer (a.heap.start+base+16) ++ [.release base want order,.success])) := by
  obtain ⟨bound,_,diff⟩ := newBounds l ok
  have sz := l.admitted.1
  have run := transferWalk (c := payloadCapacity want) l (moved l ok) (by omega) (by omega)
  rw [if_neg diff] at run
  exact ⟨_,_,replacementOutcome l ok need,.step (.grow small need) (.step (.allocate small)
    (.step (.acquired ok) (run.append (.step (.release ok) (.one .success)))))⟩

theorem roomWalk (b : Buffers) (l : Layout a) (small : a.requestSlots ≤ a.heap.bytes)
    (full : pressure a) : Resolves l .count (.count :: (publicKey b l).room) := by
  unfold Public.room
  rw [show (publicKey b l).g.count = _ from (scanCount l).1, publicSelection]
  split
  next fits => exact enoughWalk l small full (Nat.not_lt_of_ge fits)
  next no =>
    have need : needsReplacement a := Nat.lt_of_not_ge no
    cases ok : selection l.resources with
    | none =>
      exact ⟨_,_,unchangedOutcome l (.failed need ok),
        .step (.grow small need) (.step (.allocate small) (.step (.missed ok) (.one .failure)))⟩
    | some choice =>
      obtain ⟨want,order,base⟩ := choice
      exact growWalk l small need ok

theorem fullWalk (b : Buffers) (l : Layout a) :
    Resolves l .start (publicKey b l).path := by
  unfold Public.path
  dsimp only
  split
  next z =>
    have zero : a.requestSlots = 0 := z
    have count := (historySpace l).1
    have spare : ¬ pressure a := by unfold pressure;omega
    exact ⟨_,_,unchangedOutcome l (.spare spare),.step (.zero zero) (.one .success)⟩
  next nz =>
    have nonzero : a.requestSlots ≠ 0 := nz
    split
    next big =>
      obtain ⟨need,none⟩ := tooLarge l big
      exact ⟨_,_,unchangedOutcome l (.failed need none),
        .step (.nonzero nonzero) (.step (.large big) (.one .failure))⟩
    next notBig =>
      have small : a.requestSlots ≤ a.heap.bytes := Nat.le_of_not_gt notBig
      rw [show (publicKey b l).g.times.length = a.history.entries.length from List.length_map _]
      split
      next fit =>
        have room : ¬ pressure a := Nat.not_lt_of_ge fit
        exact ⟨_,_,unchangedOutcome l (.spare room),.step (.nonzero nonzero) (.step (.bounded small)
          (.step (.room room) (.one .success)))⟩
      next no =>
        have full : pressure a := Nat.lt_of_not_ge no
        obtain ⟨k,r,out,run⟩ := roomWalk b l small full
        simp only [List.append_assoc,List.cons_append,List.nil_append]
        exact ⟨_,_,out,.step (.nonzero nonzero) (.step (.bounded small)
          (.step (.full full) (.step .init ((searchWalk l).append run))))⟩

end Quic.HistoryReserve.Registered
