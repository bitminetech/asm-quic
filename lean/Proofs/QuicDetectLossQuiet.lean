import Proofs.QuicDetectLossScanRead

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (readWord)

variable {mem m out : Bytes} {p : Buffers} {a : Input mem p}

theorem no_losses (x : Expected.Input) (empty : x.occupied = []) :
    lastLoss x = 0 ∧ span x = 0 := by
  have xs : (scanResult x).lost = [] := by
    rw [← prefix_complete,empty]
    exact congrArg Result.lost (prefix_zero x).1
  rw [lastLoss,span,xs]
  cases first : x.firstRTT <;> exact ⟨rfl,rfl⟩

theorem quiet_post (valid : a.x.space ≤ 2) (ack : a.x.largestAcked ≠ none)
    (prog : Progress p.extent a.c a.x (stateBytes mem p) a.x.occupied.length m)
    (none : lastLoss a.x = 0 ∧ span a.x = 0) (same : View p out m) :
    Effect p.extent a.c a.x (stateBytes mem p) out := by
  rw [Effect,if_pos valid,if_neg ack]
  refine ⟨m,m,prog,?_,?_,?_⟩
  · rw [CongestionEffect,if_pos none.1]
    exact fun _ _ => rfl
  · rw [PersistentEffect,if_pos none.2]
    exact same
  · have fit : timerOffset a.c a.x + 8 ≤ p.extent := (a.spaceField 56 (by decide) (by decide)).fit
    rw [same.word fit,Progress.timer (a := a) prog valid,deadline,prefix_complete]

theorem empty_post (valid : a.x.space ≤ 2) (ack : a.x.largestAcked ≠ none)
    (empty : a.x.occupied = [])
    (h : View p out (cleared (stateBytes mem p) a.c a.x)) :
    Effect p.extent a.c a.x (stateBytes mem p) out := by
  refine quiet_post (a := a) (m := out) valid ack ?_ (no_losses _ empty) (fun _ _ => rfl)
  rw [empty]
  exact start_scan h

end Quic.DetectLoss.Registered
