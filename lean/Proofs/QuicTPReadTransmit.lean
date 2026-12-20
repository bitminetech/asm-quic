import Proofs.QuicTPReadFlagBytes

namespace Quic.TPRead.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes readLE)
open Quic.StreamFree.Registered (wordAt written wordWritten)
open Quic.Put24.Contract (Profile)

set_option maxHeartbeats 1500000

variable {p : Profile} {b : Buffers} {m s t : Bytes} {q : Pending}

def priorMax (b : Buffers) (m : Bytes) := (state (view m b.connection)).txMax

theorem BeforeTx.operands (h : BeforeTx b m s q) (g : Geometry p b) :
    wordAt s (fieldAddr b 2056) = BitVec.ofNat 64 q.limits.maxData ∧
    wordAt s (fieldAddr b 2112) = BitVec.ofNat 64 (priorMax b m) := by
  rw [fieldWord g _ (by decide : 2056 < extent),fieldWord g _ (by decide : 2112 < extent)]
  constructor
  · apply congrArg (BitVec.ofNat 64)
    have goal := readback_word (view m b.connection) q 2 q.limits.maxData (by decide)
      h.staged.words.2.2.1 rfl
    refine Eq.trans ?_ goal
    apply Quic.StreamDropRx.readLE_agree
    intro i hi
    rw [h.record _ (by unfold extent;omega),if_pos (by omega)]
  · apply congrArg (BitVec.ofNat 64)
    simp only [priorMax,state]
    apply Quic.StreamDropRx.readLE_agree
    intro i hi
    rw [h.record _ (by unfold extent;omega),if_neg (by omega)]

def Published (b : Buffers) (m t : Bytes) (q : Pending) : Prop :=
  ∀ i < extent, view t b.connection i = publish (view m b.connection) q i

theorem BeforeTx.finished (h : BeforeTx b m s q) (g : Geometry p b)
    (kept : ∀ i < 2112, view t b.connection i = view s b.connection i)
    (result : wordAt t (fieldAddr b 2112) =
      BitVec.ofNat 64 (max (priorMax b m) q.limits.maxData)) :
    Published b m t q := by
  intro i hi
  by_cases early : i < 2112
  · rw [kept _ early,h.record _ hi,if_pos early]
  have limit : i < 2120 := hi
  have bound : max (priorMax b m) q.limits.maxData < 2^64 :=
    committed_tx_bound h.staged (tx_bound _)
  have correct := readback_word (view m b.connection) q 9 _ (by decide) bound rfl
  have eq : readLE t (fieldAddr b 2112).toNat 8 =
      readLE (publish (view m b.connection) q) 2112 8 := by
    have bd : readLE t (fieldAddr b 2112).toNat 8 < 2^64 := Quic.StreamDropRx.readLE_bound _ _ _
    refine Eq.trans ?_ correct.symm
    simpa only [wordAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bd,Nat.mod_eq_of_lt bound]
      using congrArg BitVec.toNat result
  have val := Quic.OnOpenStream.sameBytes eq (i-2112) (by omega)
  rw [fieldPosition g (by decide : 2112 < extent),Nat.add_assoc,Nat.add_sub_of_le (by omega : 2112 ≤ i)] at val
  exact val

theorem BeforeTx.store (h : BeforeTx b m s q) (g : Geometry p b)
    (store : t = written s (fieldAddr b 2112)
      (BitVec.ofNat 64 (max (priorMax b m) q.limits.maxData))) :
    Published b m t q := by
  apply h.finished g
  · exact fun i hi => (written_record g (d := 2112) (by decide) store).2 i (by omega)
  · rw [store,wordWritten]

theorem BeforeTx.keep (h : BeforeTx b m s q) (g : Geometry p b)
    (full : q.limits.maxData ≤ priorMax b m) : Published b m s q := by
  apply h.finished g (fun _ _ => rfl)
  rw [Nat.max_eq_left full]
  exact (h.operands g).2

theorem Published.correct {wire : Wire} (h : Published b m t q)
    (ok : parse (context (view m b.connection)) (wire.length / 2) {} wire = some q) :
    outcome (view m b.connection) (view t b.connection) wire 0 := by
  rw [outcome,reference,after,ok]
  exact ⟨rfl,h⟩

end Quic.TPRead.Registered
