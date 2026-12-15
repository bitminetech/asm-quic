import Proofs.QuicDropSpaceRecordsWords

namespace Quic.DropSpaceRecords

set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

variable {q : Request} {r : Ring} {l : Layout q r}

theorem connectionSize : connectionStride = 2520 := by decide

theorem ValidLayout.recordsAfter (v : ValidLayout q r l) (occupied : 0 < r.count) :
    q.connection + connectionStride ≤ r.records :=
  Nat.le_trans (connectionRoom v) (v.recordsSeparate (Nat.lt_of_lt_of_le occupied v.ringOccupied))

theorem ValidLayout.headLt (v : ValidLayout q r l) (occupied : 0 < r.count) : r.head < r.capacity := by
  have := v.ringOccupied
  rcases v.ringHead with h|⟨h,_⟩ <;> omega

theorem ValidLayout.infoAfter (v : ValidLayout q r l) {j : Nat} (hj : j < r.count) :
    q.connection + connectionStride ≤ r.infoOffset j :=
  Nat.le_trans (v.recordsAfter (by omega)) (infoRoom v j hj).1

/-- State immediately before testing logical index i. An idempotent store
models the initial flight count until the first contributing retirement. -/
def progress (s : Bytes) (q : Request) (r : Ring) (i : Nat) : Bytes :=
  let (data, total) := sweep s q r i
  writeWord data (flight q) (readWord s (flight q) - total)

def info (s : Bytes) (r : Ring) (i : Nat) := readWord s (r.infoOffset i)

def iteration (s : Bytes) (q : Request) (r : Ring) (i : Nat) : Bytes :=
  let old := info s r i
  if selected q.space old then
    let cleared := writeWord s (r.infoOffset i) (retire old)
    if inFlight old then writeWord cleared (flight q) (readWord s (flight q) - packetSize old)
    else cleared
  else s

theorem start (s : Bytes) (q : Request) (r : Ring) : progress s q r 0 = s :=
  by simp only [progress,sweep,Nat.sub_zero,writeRead]

theorem progressFlight (s : Bytes) (q : Request) (r : Ring) (i : Nat) :
    readWord (progress s q r i) (flight q) =
      readWord s (flight q) - (sweep s q r i).2 := by
  apply readWritten
  have := readBound s (flight q)
  omega

theorem sweptOutside (s : Bytes) (q : Request) (r : Ring) (i a : Nat)
    (apart : ∀ j < i, a+8 ≤ r.infoOffset j ∨ r.infoOffset j+8 ≤ a) :
    readWord (sweep s q r i).1 a = readWord s a := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have prior := ih (fun j hj => apart j (by omega))
    simp only [sweep]
    split
    · exact (readWord_writeWord_outside _ _ _ _ (apart i (by omega))).trans prior
    · exact prior

theorem infoCurrent (v : ValidLayout q r l) (s : Bytes) {i : Nat} (hi : i < r.count) :
    info (progress s q r i) r i = info s r i := by
  have top := v.infoAfter hi
  rw [connectionSize] at top
  unfold info progress
  rw [readWord_writeWord_outside _ _ _ _ (by unfold flight;omega)]
  apply sweptOutside
  intro j hj
  have := v.ringOccupied
  exact slotInfoApart r (v.headLt (by omega)) (by omega) (by omega) (by omega)

private theorem update (s : Bytes) (x y old removed w : Nat) (different : x+8 ≤ y)
    (sel fl : Bool) :
    (if sel then
       let cleared := writeWord (writeWord s x (old-removed)) y (retire w)
       if fl then writeWord cleared x (old-removed-packetSize w) else cleared
     else writeWord s x (old-removed)) =
    writeWord (if sel then writeWord s y (retire w) else s) x
      (old - (removed + if sel && fl then packetSize w else 0)) := by
  rw [commute _ _ _ (Or.inl different)]
  cases sel <;> cases fl <;> simp only [Bool.false_eq_true,if_false,if_true,Bool.false_and,
    Bool.true_and,Nat.add_zero,overwrite,subtractRetired]

theorem progressStep (v : ValidLayout q r l) (s : Bytes) {i : Nat} (hi : i < r.count) :
    iteration (progress s q r i) q r i = progress s q r (i+1) := by
  have top := v.infoAfter hi
  rw [connectionSize] at top
  have diff : flight q + 8 ≤ r.infoOffset i := by unfold flight;omega
  unfold iteration
  rw [infoCurrent v s hi,progressFlight]
  simp only [progress,sweep,retiredFlight,info]
  exact update (sweep s q r i).1 (flight q) (r.infoOffset i) (readWord s (flight q))
    (sweep s q r i).2 (readWord s (r.infoOffset i)) diff
    (selected q.space (readWord s (r.infoOffset i))) (inFlight (readWord s (r.infoOffset i)))

theorem progressHeader (v : ValidLayout q r l) (s : Bytes) {i a : Nat} (hi : i ≤ r.count)
    (before : a + 8 ≤ flight q) :
    readWord (progress s q r i) a = readWord s a := by
  unfold progress
  rw [readWord_writeWord_outside _ _ _ _ (.inl before)]
  apply sweptOutside
  intro j hj
  have top := v.infoAfter (j := j) (by omega)
  rw [connectionSize] at top
  unfold flight at before
  omega

theorem progressRing (v : ValidLayout q r l) (s : Bytes) {i : Nat} (hi : i ≤ r.count) :
    ring (progress s q r i) q = ring s q := by
  unfold ring
  simp (disch := unfold flight;omega) only [progressHeader v s hi]

def complete (s : Bytes) (q : Request) (r : Ring) := writeWord (progress s q r r.count) (spaceOutstanding q) 0

theorem completed (s req : Bytes) (q : Request) (hq : decode req = q)
    (r : Ring) (hr : ring s q = r) (l : Layout q r) (v : ValidLayout q r l) :
    run s req = (tidy (complete s q r) q r, 0) := by
  have flightSame : readWord (sweep s q r r.count).1 (flight q) = readWord s (flight q) := by
    apply sweptOutside
    intro j hj
    have top := v.infoAfter hj
    rw [connectionSize] at top
    unfold flight
    omega
  simp only [run,hq,hr,complete,progress]
  split
  · rename_i total
    rw [total,Nat.sub_zero,← flightSame,writeRead]
  · rfl

end Quic.DropSpaceRecords
