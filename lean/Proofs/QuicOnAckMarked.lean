import Proofs.QuicOnAckFixedRanges
import Proofs.QuicOnAckLayout

namespace Quic.OnAck

namespace Receipt

private theorem flagsMatch (info : Word) :
    info &&& 12#64 = 8#64 ↔ info.getLsbD 2 = false ∧ info.getLsbD 3 = true := by
  constructor
  · intro equal
    constructor
    · have bit := congrArg (fun x : Word => x.getLsbD 2) equal
      simpa only [BitVec.getLsbD_and, show (12#64).getLsbD 2 = true from rfl,
        show (8#64).getLsbD 2 = false from rfl, Bool.and_true] using bit
    · have bit := congrArg (fun x : Word => x.getLsbD 3) equal
      simpa only [BitVec.getLsbD_and, show (12#64).getLsbD 3 = true from rfl,
        show (8#64).getLsbD 3 = true from rfl, Bool.and_true] using bit
  · rintro ⟨fresh, known⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i inside
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
    have mask : 12 = ((2^2 : Nat) ||| 2^3) := rfl
    simp only [mask, Nat.testBit_or, Nat.testBit_two_pow,
      show Nat.testBit 8 i = decide (3 = i) from @Nat.testBit_two_pow 3 i,
      decide_eq_true inside, Bool.true_and]
    by_cases i2 : 2 = i
    · subst i
      simpa using fresh
    · by_cases i3 : 3 = i
      · subst i
        simpa using known
      · simp [i2, i3]

theorem fresh_iff (r : Receipt) :
    r.fresh ↔ r.retained.row.acknowledged = false ∧ r.retained.nonEliciting = true :=
  flagsMatch r.info

theorem covers (r : Receipt) (sp delay : Word) (rs : List Range) :
    r.covered sp rs = (Ack.mk sp.toNat rs delay).covers r.retained.row.space r.retained.row.number := by
  apply Bool.eq_iff_iff.mpr
  simp only [covered,Ack.covers,retained,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,BitVec.toNat_inj]
  all_goals grind

def checked (sp : Word) (rs : List Range) (r : Receipt) :=
  if r.covered sp rs then r.mark else r

theorem checkedRow (r : Receipt) (sp delay : Word) (rs : List Range) :
    (checked sp rs r).retained.row = { r.retained.row with
      acknowledged := r.retained.row.acknowledged ||
        (Ack.mk sp.toNat rs delay).covers r.retained.row.space r.retained.row.number } := by
  rw [← covers]
  unfold checked
  cases r.covered sp rs
  · simp
  simp only [if_true,Bool.or_true]
  have same : r.mark.space = r.space := history_mark_preserves_space r.info
  have acked : r.mark.info.getLsbD 2 = true := history_mark_acknowledged r.info
  simp only [retained,same,acked]
  rfl

theorem checkedRows (rows : List Receipt) (sp delay : Word) (rs : List Range) :
    (rows.map (checked sp rs)).map (fun r => r.retained.row) =
      (rows.map (fun r => r.retained.row)).map (fun row => { row with
        acknowledged := row.acknowledged ||
          (Ack.mk sp.toNat rs delay).covers row.space row.number }) := by
  induction rows with
  | nil => rfl
  | cons r rows ih => simp only [List.map_cons,checkedRow r sp delay rs,ih]

end Receipt

namespace Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt written wordPreserved wordWritten subvalid)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.Put24.Contract (Profile)

variable {p : Profile} {b : Buffers} {m : Bytes} {v w : Address} {r : Receipt}
    {rows : List Receipt} {rs : List Range} {sp : Address}

theorem Block24.position (h : Block24 b v) (g : Geometry p b) {d : Nat} (fit : d+8 ≤ 24) :
    (v + BitVec.ofNat 64 d).toNat = v.toNat + d :=
  offset_nat (subvalid g.state h.span) fit (by decide)

theorem earlier (g : Geometry p b) (data : Rows b m v rows)
    (le : rows ≠ [] → w.toNat+8 ≤ v.toNat) :
    wordAt (markRows sp rs m v rows) w = wordAt m w := by
  induction rows generalizing v m with
  | nil => rfl
  | cons r rows ih =>
    cases data with
    | cons head step tail =>
      have before := le (by simp)
      have pos : (v+16).toNat = v.toNat+16 := head.position g (d := 16) (by decide)
      rw [markRows,ih (Rows.afterRow g head step tail sp rs)
        (fun nonempty => by rw [step nonempty];omega)]
      unfold updateRow
      split
      · exact wordPreserved _ _ _ _ (.inr (by omega))
      rfl

theorem Rows.marked (g : Geometry p b) (data : Rows b m v rows) (sp : Address) (rs : List Range) :
    Rows b (markRows sp rs m v rows) v (rows.map (Receipt.checked sp rs)) := by
  induction rows generalizing v m with
  | nil => exact .nil _
  | cons r rows ih =>
    cases data with
    | cons head step tail =>
      have rest := Rows.afterRow g head step tail sp rs
      have h8 : (v+8).toNat = v.toNat+8 := head.position g (d := 8) (by decide)
      have h16 : (v+16).toNat = v.toNat+16 := head.position g (d := 16) (by decide)
      rw [List.map_cons,markRows]
      refine .cons ⟨head.toBlock24,?_,?_,?_⟩ (fun ne => step (by simpa using ne)) (ih rest)
      · rw [earlier g rest (fun ne => by rw [step ne];omega)]
        unfold updateRow Receipt.checked
        split
        · exact (wordPreserved _ _ _ _ (.inr (by omega))).trans head.number
        exact head.number
      · rw [earlier g rest (fun ne => by rw [step ne];omega)]
        unfold updateRow Receipt.checked
        split
        · exact (wordPreserved _ _ _ _ (.inr (by omega))).trans head.time
        exact head.time
      · rw [earlier g rest (fun ne => by rw [step ne];omega)]
        unfold updateRow Receipt.checked
        split
        · exact wordWritten _ _ _
        exact head.info

theorem Table.result (g : Geometry p b) (table : Table b m rows)
    {u : Bytes} {slots : List (Nat × Address)} (sp : Address) (rs : List Range)
    (bank : Installed p b (markRows sp rs m (historyBase b m) rows) u slots) :
    Rows b u (historyBase b m) (rows.map (Receipt.checked sp rs)) := by
  have initial : Rows b m (historyBase b m) rows := by
    by_cases empty : sent b m = 0
    · rw [table.absent empty]
      exact .nil _
    exact (table.allocated empty).2.2
  have lift {v : Address} {xs : List Receipt} {t : Bytes}
      (h : Rows b t v xs) (agree : Installed p b t u slots) : Rows b u v xs := by
    induction h with
    | nil => exact .nil _
    | cons head step _ ih =>
      exact .cons ⟨head.toBlock24,(agree.stateWord g (head.first g)).trans head.number,
        (agree.stateWord g (head.hit g (d := 8) (by decide))).trans head.time,
        (agree.stateWord g (head.hit g (d := 16) (by decide))).trans head.info⟩ step ih
  exact lift (initial.marked g sp rs) bank

end Registered

end Quic.OnAck
