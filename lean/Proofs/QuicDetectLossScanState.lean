import Expected.QuicDetectLossDecisions
import Proofs.QuicDetectLossScanRead
import Proofs.QuicDetectLossTrailerData

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (readWord)

variable {p : Buffers} {mem m arg u out : Bytes} {i n c k : Nat} {x : Expected.Input}

/-- A loss callback never releases storage. Replacing the byte view outside the
    state arena therefore preserves the entire result, including ownership. -/
private theorem loss_progress {freed} (req : RecordGone.request arg = ⟨c,k,false⟩)
    (h : RecordGone.Progress p.extent m arg n freed u) :
    freed = [] ∧ ∀ v, View p v u → RecordGone.Progress p.extent m arg n freed v := by
  induction h with
  | start effect =>
    exact ⟨rfl,fun _ same => .start fun j bound => (same j bound).trans (effect j bound)⟩
  | @advance idx old before f released after prev atIndex step ih =>
    have info := RecordGone.Registered.get_frame _ _ atIndex
    rw [req] at info
    cases step with
    | loss kind effect =>
      refine ⟨by simp [ih.1],fun v same => .advance prev atIndex (.loss kind ?_)⟩
      exact fun j bound => (same j bound).trans (effect j bound)
    | ack kind => exact False.elim (Bool.noConfusion (kind.symm.trans info.2.2.2))

theorem Progress.reframe (h : Progress p.extent c x mem i m) (same : View p out m) :
    Progress p.extent c x mem i out := by
  cases h with
  | reset effect => exact .reset fun j bound => (same j bound).trans (effect j bound)
  | keep prev index kept effect =>
    exact .keep prev index kept fun j bound => (same j bound).trans (effect j bound)
  | remove prev index lost req effect =>
    obtain ⟨freed,current,_,_⟩ := effect
    obtain ⟨empty,move⟩ := loss_progress (p := p) req current
    subst freed
    exact .remove prev index lost req ⟨[],move out same,by simp,by simp⟩

def rowPtr (p : Buffers) (r : Ring) (x : Expected.Input) (rows : List HistoryEntry) :=
  historyPtr p r + BitVec.ofNat 64 (24 * (x.history.length - rows.length))

theorem rowPtr_start (p : Buffers) (r : Ring) (x : Expected.Input) :
    rowPtr p r x x.history = historyPtr p r := by simp [rowPtr]

theorem Input.indexFits (a : Input mem p) (valid : a.x.space ≤ 2) (le : i ≤ a.x.occupied.length) :
    (BitVec.ofNat 64 i).toNat = i := by
  have fit : a.x.occupied.length < 2^64 := by
    rw [← (a.data valid).count]
    exact BitVec.isLt _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem latestLoss_start (x : Expected.Input) : latestLossW x 0 = 0 := by
  unfold latestLossW
  rw [(prefix_zero x).1]
  rfl

end Quic.DetectLoss.Registered
