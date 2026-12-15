import Proofs.QuicDropSpaceRecordsProgress

namespace Quic.DropSpaceRecords

set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

variable {q : Request} {r : Ring} {l : Layout q r}

theorem ValidLayout.spaceRoom (v : ValidLayout q r l) :
    spaceOutstanding q + 8 ≤ q.connection + 2192 := by
  have h := v.spaceBound
  have eq : q.space = 0 ∨ q.space = 1 ∨ q.space = 2 := by omega
  unfold spaceOutstanding spaceOffset
  rcases eq with a|a|a <;> rw [a] <;>
    simp [Quic.Space.offset,Quic.Space.PacketNumberSpace.index] <;> omega

theorem completeRing (v : ValidLayout q r l) (s : Bytes) :
    ring (complete s q r) q = ring s q := by
  apply Eq.trans _ (progressRing v s (i := r.count) (Nat.le_refl _))
  unfold complete ring
  have := v.spaceRoom
  simp (disch := omega) only [readWord_writeWord_outside]

theorem sweptEarlier (v : ValidLayout q r l) (s : Bytes) {i j : Nat} (hi : i ≤ r.count)
    (hj : j < i) :
    info (sweep s q r i).1 r j =
      if selected q.space (info s r j) then retire (info s r j) else info s r j := by
  induction i with
  | zero => omega
  | succ i ih =>
    have occupied := v.ringOccupied
    have head := v.headLt (by omega)
    by_cases e : i = j
    · subst j
      have prior : info (sweep s q r i).1 r i = info s r i := by
        apply sweptOutside
        intro k hk
        exact slotInfoApart r head (by omega) (by omega) (by omega)
      simp only [sweep,info]
      split
      · apply readWritten
        have := readBound s (r.infoOffset i)
        unfold retire
        omega
      · exact prior
    · have prior := ih (by omega) (by omega)
      have apart := slotInfoApart r head (i := j) (j := i) (by omega) (by omega) (by omega)
      simp only [sweep]
      split
      · exact (readWord_writeWord_outside _ _ _ _ apart).trans prior
      · exact prior

theorem completeInfo (v : ValidLayout q r l) (s : Bytes) {i : Nat} (hi : i < r.count) :
    info (complete s q r) r i =
      if selected q.space (info s r i) then retire (info s r i) else info s r i := by
  have top := v.infoAfter hi
  rw [connectionSize] at top
  have := v.spaceRoom
  unfold complete progress info
  rw [readWord_writeWord_outside _ _ _ _ (by omega),
    readWord_writeWord_outside _ _ _ _ (by unfold flight;omega)]
  exact sweptEarlier v s (Nat.le_refl _) hi

def survivors (s : Bytes) (r : Ring) (j : Nat) :=
  (s (r.records + RingTidy.recordSize*j + RingTidy.infoOffset + 3)).toNat.testBit 0

def PublicRecord.survives (row : PublicRecord) (space : Nat) := row.live && !(row.space == space)

private theorem selectBit {α : Type} (flag : α → Bool) (old next : α) (which : Bool)
    (off : flag old = true → flag next = false) :
    flag (if flag old && which then next else old) = (flag old && !which) := by
  cases a : flag old <;> cases which <;> simp [a]
  exact off a

private theorem oldLive (w space : Nat) :
    live (if selected space w then retire w else w) = (publicRecord w).survives space :=
  selectBit live w (retire w) (packetSpace w == space) (fun h => liveRetired h)

theorem liveAfter (v : ValidLayout q r l) (s : Bytes) {i : Nat} (hi : i < r.count) :
    survivors (complete s q r) r (r.slot i) = (publicRecord (info s r i)).survives q.space := by
  change ((complete s q r) (r.infoOffset i + 3)).toNat.testBit 0 = _
  rw [wordBit]
  change live (info (complete s q r) r i) = _
  rw [completeInfo v s hi]
  exact oldLive (info s r i) q.space

theorem tidyEqual {a b : Nat → Bool} {i n : Nat}
    (eq : ∀ j, i ≤ j → j < i+n → a j = b j) :
    RingTidy.retiredPrefix a i n = RingTidy.retiredPrefix b i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [RingTidy.retiredPrefix,RingTidy.retiredPrefix,eq i (Nat.le_refl _) (by omega)]
    rw [ih (i := i+1) (fun j lo hi => eq j (by omega) (by omega))]

theorem sameRemoval (v : ValidLayout q r l) {s t : Bytes}
    (pub : ∀ i < r.count, publicRecord (info s r i) = publicRecord (info t r i)) :
    RingTidy.removed (survivors (complete s q r) r) r.capacity r.head r.count =
      RingTidy.removed (survivors (complete t q r) r) r.capacity r.head r.count := by
  apply tidyEqual
  intro j _ hj
  rw [Nat.zero_add] at hj
  change survivors _ _ (r.slot j) = survivors _ _ (r.slot j)
  rw [liveAfter v s hj,liveAfter v t hj,pub j hj]

end Quic.DropSpaceRecords
