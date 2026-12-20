import Proofs.QuicTPReadPublication
import Proofs.QuicTPReadTokenByte

namespace Quic.TPRead.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes readLE)
open Quic.HeapAlloc.Registered (offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt written wordWritten submem subvalid)
open Quic.Put24.Contract (Profile)

variable {p : Profile} {b : Buffers} {m orig s t : Bytes}
    {q : Pending} {slots : List (Nat × Address)} {j d : Nat} {v : Wire}

theorem writtenByte (s : Bytes) (x y : Address) (hi : j < 8) :
    (written s x y (x.toNat+j)).toNat = y.toNat / 2^(8*j) % 2^8 := by
  simp [written,Quic.HeapAlloc.Write.apply,hi,EthLib.Base.ByteOrder.toLE,Vector.getD,
    Nat.shiftRight_eq_div_pow]

theorem flagByte (s : Bytes) (x : Address) (hi : j < 8) :
    written s x (wordAt s x ||| 65536) (x.toNat+j) =
      if j = 2 then s (x.toNat+j) ||| 1 else s (x.toNat+j) := by
  have keep : written s x (wordAt s x) (x.toNat+j) = s (x.toNat+j) :=
    wordBytes (wordWritten s x (wordAt s x)) j hi
  have old := writtenByte s x (wordAt s x) hi
  rw [keep] at old
  have bit : (65536 : Nat) / 2^(8*j) % 2^8 = if j = 2 then 1 else 0 := by
    have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  apply UInt8.toNat_inj.mp
  rw [writtenByte _ _ _ hi,BitVec.toNat_or,Nat.or_div_two_pow,Nat.or_mod_two_pow,← old,
    show (65536 : Address).toNat = 65536 from rfl,bit]
  split <;> simp

theorem fieldPosition (g : Geometry p b) (hd : d < extent) :
    (fieldAddr b d).toNat = b.connection.toNat+d :=
  offset_nat g.record (w := 1) hd (by decide)

theorem fieldWord (g : Geometry p b) (s : Bytes) (hd : d < extent) :
    wordAt s (fieldAddr b d) = BitVec.ofNat 64 (readLE (view s b.connection) d 8) := by
  rw [wordAt,fieldPosition g hd]
  apply congrArg (BitVec.ofNat 64)
  apply Quic.StreamDropRx.readLE_agree
  intro i _
  rw [view,Nat.add_assoc]

theorem Publishing.tokenBytes (h : Publishing p b m orig s q slots 9) (g : Geometry p b)
    (ok : q.token = some v) (hi : j < 16) :
    s ((tokenBase p b).toNat+j) = v[j]?.getD 0 := by
  have eq := h.prepared.token v ok
  have hit := g.tokenByte hi
  have keep := h.scratch _ (submem g.tokenWritable hit.1)
  rw [hit.2.2,g.tokenPos] at keep
  rw [g.tokenPos,keep,← eq]
  simp [octets,hi]

structure BeforeFlag (b : Buffers) (m s : Bytes) (q : Pending) : Prop where
  staged : Staged q
  record : ∀ i < extent, view s b.connection i =
    if (144 ≤ i ∧ i < 160) ∨ (2040 ≤ i ∧ i < 2112) then publish (view m b.connection) q i
    else view m b.connection i

theorem Publishing.hasToken (h : Publishing p b m orig s q slots 9) (g : Geometry p b)
    (ok : q.token = some v)
    (away : ∀ i, ¬ (144 ≤ i ∧ i < 160) → view t b.connection i = view s b.connection i)
    (copy : ∀ i < 16, view t b.connection (144+i) = s ((tokenBase p b).toNat+i)) :
    BeforeFlag b m t q := by
  refine ⟨h.prepared.tracked.staged,?_⟩
  intro i hi
  by_cases tok : 144 ≤ i ∧ i < 160
  · rw [if_pos (.inl tok)]
    have val := copy (i-144) (by omega)
    rw [Nat.add_sub_of_le tok.1,h.tokenBytes g ok (by omega)] at val
    have len := h.prepared.tracked.staged.token v ok
    have idx : i-144 < v.length := by omega
    rw [val,publish,if_neg (by omega),ok]
    simp [show i ≠ 74 by omega,tok,List.getElem?_eq_getElem idx]
  · rw [away i tok,h.record i hi]
    simp only [tok,false_or]

theorem Publishing.tokenPair (h : Publishing p b m orig s q slots 9) (g : Geometry p b)
    (ok : q.token = some v) {mid : Bytes}
    (first : mid = written s (fieldAddr b 144) (wordAt s (tokenBase p b)))
    (second : t = written mid (fieldAddr b 152) (wordAt s (tokenBase p b+8))) :
    BeforeFlag b m t q := by
  have pos := fieldPosition g (d := 144) (by decide)
  have room : b.connection.toNat + 2120 ≤ 2^64 := g.record
  have fit : (fieldAddr b 144).toNat + 16 ≤ 2^64 := by omega
  have away := (written_record g (d := 144) (by decide) first).2
  have away' := (written_record g (d := 152) (by decide) second).2
  have add : fieldAddr b 152 = fieldAddr b 144+8 := by
    rw [fieldAddr,fieldAddr,BitVec.add_assoc];rfl
  rw [add] at second
  have eq := (pairBytes fit (subvalid g.scratch g.tokenWritable) first second).2
  apply h.hasToken g ok
  · intro i hi
    rw [away' i (by omega),away i (by omega)]
  · intro i hi
    have byte := eq i hi
    rw [pos,Nat.add_assoc] at byte
    exact byte

structure BeforeTx (b : Buffers) (m s : Bytes) (q : Pending) : Prop where
  staged : Staged q
  record : ∀ i < extent, view s b.connection i =
    if i < 2112 then publish (view m b.connection) q i else view m b.connection i

theorem Publishing.noToken (h : Publishing p b m orig s q slots 9) (none : q.token = Option.none) :
    BeforeTx b m s q := by
  refine ⟨h.prepared.tracked.staged,?_⟩
  intro i hi
  rw [h.record i hi]
  by_cases lo : i < 2040
  · simp [publish,none,Nat.not_le.mpr lo]
  · simp [Nat.le_of_not_gt lo]

theorem BeforeFlag.finish (h : BeforeFlag b m s q) (g : Geometry p b)
    (ok : q.token = some v)
    (store : t = written s (fieldAddr b 72) (wordAt s (fieldAddr b 72) ||| 65536)) :
    BeforeTx b m t q := by
  have outside := (written_record g (d := 72) (by decide) store).2
  refine ⟨h.staged,?_⟩
  intro i hi
  by_cases hit : 72 ≤ i ∧ i < 72+8
  · have act := flagByte s (fieldAddr b 72) (j := i-72) (by omega)
    rw [fieldPosition g (by decide : 72 < extent),Nat.add_assoc,Nat.add_sub_of_le hit.1] at act
    have prev := h.record i hi
    rw [if_neg (by omega)] at prev
    rw [if_pos (by omega)]
    have flag : publish (view m b.connection) q i =
        if i = 74 then view m b.connection i ||| 1 else view m b.connection i := by
      rw [publish,if_neg (by omega),ok]
      simp [show ¬ (144 ≤ i ∧ i < 160) by omega]
    rw [flag,← prev,store,view,act]
    simp only [view,show (i-72 = 2) = (i = 74) by apply propext;omega]
  · rw [outside _ hit,h.record i hi]
    by_cases part : (144 ≤ i ∧ i < 160) ∨ (2040 ≤ i ∧ i < 2112)
    · rw [if_pos part,if_pos (by omega)]
    · rw [if_neg part]
      split
      · rw [publish,if_neg (by omega),ok]
        simp [show i ≠ 74 by omega,show ¬ (144 ≤ i ∧ i < 160) by omega]
      · rfl

end Quic.TPRead.Registered
