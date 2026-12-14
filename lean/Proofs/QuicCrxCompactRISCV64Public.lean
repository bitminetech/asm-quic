import Proofs.QuicCrxCompactRISCV64Run

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000


open Quic.Reference.CrxCompact

theorem publicStatus {a b : Quic.Reference.CrxCompact.State}
    (h : a.base = b.base ∧ a.taken = b.taken ∧ a.ranges = b.ranges) : status a = status b := by
  unfold status valid contiguousPrefix
  rw [h.1, h.2.1, h.2.2]

theorem wordsPublic {a b : Bytes} {space : Word} {i : Nat} (rel : rangeAt a space i = rangeAt b space i) :
    word a (slotAt space i) = word b (slotAt space i) ∧
      word a (offset (slotAt space i) 8) = word b (offset (slotAt space i) 8) :=
  ⟨BitVec.eq_of_toNat_eq (congrArg Range.start rel), by
    simp only [slotAt, offsetAdd]
    exact BitVec.eq_of_toNat_eq (congrArg Range.stop rel)⟩

structure PublicInput (l l' : Load .linuxRV) (s s' : Guest) : Prop where
  keys : key l s = key l' s'
  pc : l.actualEntry = l'.actualEntry
  origin : baseWord l s = baseWord l' s'
  taken : takenWord l s = takenWord l' s'
  count : countWord l s = countWord l' s'
  ranges : ∀ i, i < 4 → i < (countWord l s).toNat →
    rangeAt (liveByte s s.machine) (key l s).space i =
    rangeAt (liveByte s' s'.machine) (key l' s').space i

theorem publicInput (agree : agreement machine l l' s s') : PublicInput l l' s s' := by
  have k : key l s = key l' s' := agree.1
  have view : PublicMetadata (liveByte s s.machine) (liveByte s' s'.machine) (key l s).space := agree.2
  refine ⟨k,congrArg Public.entry k,?_,?_,?_,?_⟩
  · rw [baseWord,baseWord,← k]; exact view.1
  · rw [takenWord,takenWord,← k]; exact view.2.1
  · rw [countWord,countWord,← k]; exact view.2.2.1
  · intro i hi active
    rw [← k]
    exact view.2.2.2 i hi active

theorem publicDecode (rel : PublicInput l l' s s') (small : (countWord l s).toNat ≤ 4) :
    (inputState l s).base = (inputState l' s').base ∧
      (inputState l s).taken = (inputState l' s').taken ∧
      (inputState l s).ranges = (inputState l' s').ranges := by
  refine ⟨congrArg BitVec.toNat rel.origin, congrArg BitVec.toNat rel.taken, ?_⟩
  rw [decodedList small,decodedList (l := l') (s := s') (by rw [← rel.count];exact small),← rel.count]
  apply List.map_congr_left
  intro i hi
  exact rel.ranges i (Nat.lt_of_lt_of_le (List.mem_range.mp hi) small) (List.mem_range.mp hi)

theorem PublicInput.words (rel : PublicInput l l' s s') (small : (countWord l s).toNat ≤ 4)
    (i : Nat) (active : i < (countWord l s).toNat) :
    lowWord l s i = lowWord l' s' i ∧ highWord l s i = highWord l' s' i := by
  have same := rel.ranges i (by omega) active
  rw [← rel.keys] at same
  unfold lowWord highWord slot
  rw [← rel.keys]
  exact wordsPublic same

theorem publicMove (rel : PublicInput l l' s s') (small : (countWord l s).toNat ≤ 4) :
    willMove l s ↔ willMove l' s' := by
  have info := publicDecode rel small
  unfold willMove
  rw [publicStatus info,info.2.1]

theorem publicEnd (rel : PublicInput l l' s s') (small : (countWord l s).toNat ≤ 4)
    (pos : 0 < (countWord l s).toNat) : checkedEnd l s = checkedEnd l' s' := by
  have words (i : Nat) (active : i < (countWord l s).toNat) :
      rangeWords l s i = rangeWords l' s' i :=
    Prod.ext (rel.words small i active).1 (rel.words small i active).2
  have loop (i n : Nat) (active : i+n < (countWord l s).toNat) (current : Word) :
      scanLoopEnd (rangeWords l s) i current n = scanLoopEnd (rangeWords l' s') i current n := by
    induction n generalizing i current with
    | zero => rfl
    | succ n ih =>
      rw [scanLoopEnd,scanLoopEnd,words (i+1) (by omega)]
      rw [ih (i+1) (by omega)]
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  unfold checkedEnd
  rw [← rel.count,hn,rangesGuardEnd,rangesGuardEnd,words 0 pos,rel.taken]
  rw [loop 0 n (by omega)]

end Quic.CrxCompact.RISCV64
