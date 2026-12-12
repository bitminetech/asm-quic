import Proofs.QuicRangesAddX86Invalid

namespace Quic.RangesAdd.X86_64

open X86 Quic.Baseline Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)

set_option maxRecDepth 4000 in
/-- A full disjoint ACK request preserves the registered x86-64 list byte for byte. -/
theorem registered_full_ack (os : OS) (load : Load os.profile) (s : Cpu) (index : Nat)
    (entered : Entered (registered os) load s)
    (full : RangesRemove.count (memoryBytes s.mem) s.regs.rdi.toNat = 6)
    (capacity : (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).capacity = 6)
    (ordered : ¬ (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming.stop <
      (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming.start)
    (indexFits : index ≤ 6)
    (earlier : ∀ r ∈ (active (memoryBytes s.mem) s.regs.rdi.toNat).take index,
      r.stop < (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming.start)
    (gap : ∀ r, ((active (memoryBytes s.mem) s.regs.rdi.toNat).drop index).head? = some r →
      ¬ r.stop < (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming.start ∧
        (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming.stop < r.start) :
    ∃ t trace, Runs (registered os) load s trace t ∧ trace.length ≤ 65 ∧
      (let l := layout load s
       trace = scannedTrace l.code l.list l.request 6 index 6 ++ fullAckTailTrace l.code l.stack) ∧
      (registered os).complete load s t ∧ (registered os).abi load s t ∧
      (registered os).status t = (result (registered os) load s).1.toBitVec ∧
      (registered os).after s t = (result (registered os) load s).2 := by
  obtain ⟨admitted, loans⟩ := entered
  let l := layout load s
  let m := memoryBytes s.mem
  let list := active m l.list.toNat
  have requestFits : s.regs.rsi.toNat + 24 ≤ 2 ^ 64 := loans.request
  have req : requestAt m s.regs.rsi.toNat =
      ⟨⟨s.mem.readSize .q s.regs.rsi, s.mem.readSize .q (s.regs.rsi + 8)⟩,
        (s.mem.readSize .q (s.regs.rsi + 16)).toNat⟩ := by
    simpa [m] using requestAt_machine s.mem s.regs.rsi.toNat requestFits
  have cap : s.mem.readSize .q (s.regs.rsi + 16) = 6 := by
    change (requestAt m s.regs.rsi.toNat).capacity = 6 at capacity
    rw [req] at capacity
    exact BitVec.eq_of_toNat_eq capacity
  have countNat : (s.mem.read s.regs.rdi).toNat = 6 := by
    have eq := count_machine s.mem s.regs.rdi.toNat s.regs.rdi.isLt
    rw [full] at eq
    simpa using eq.symm
  have count : entryCount s = 6 := by
    apply BitVec.eq_of_toNat_eq
    rw [entryCount, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
    exact countNat
  have size : (listLoan m l).size = 104 := by
    have capEq : (requestAt m l.request.toNat).capacity = 6 := capacity
    simp [listLoan, listBytes, capEq, RangesRemove.listSize]
  have listFits : l.list.toNat + RangesRemove.listSize (RangesRemove.count m l.list.toNat) ≤ 2^64 := by
    have valid : l.list.toNat + (listLoan m l).size ≤ 2^64 := loans.list
    rw [size] at valid
    simpa [show RangesRemove.count m l.list.toNat = 6 from full, RangesRemove.listSize] using valid
  let ptr (i : Nat) := s.regs.rdi + 8 + BitVec.ofNat 64 (16 * i)
  have addr (i : Nat) : ptr i = BitVec.ofNat 64 (RangesRemove.slotAddress l.list.toNat i) := by
    simp [ptr, RangesRemove.slotAddress, l, layout, BitVec.ofNat_add, BitVec.add_assoc]
  let row (i : Nat) : Interval := ⟨s.mem.readSize .q (ptr i), s.mem.readSize .q (ptr i + 8)⟩
  have listEq : list = (List.range 6).map row := by
    unfold list
    rw [active_machine _ _ listFits]
    have n : (s.mem.read (BitVec.ofNat 64 l.list.toNat)).toNat = 6 := by
      simpa [l, layout] using countNat
    rw [n]
    apply List.map_congr_left
    intro i _
    unfold row
    rw [addr]
  have pick (i : Nat) (hi : i < 6) : list[i]? = some (row i) := by
    rw [listEq]
    simp [hi]
  have beforeIndex (i : Nat) (hi : i < index) :
      (s.mem.readSize .q (ptr i + 8)).toNat < (s.mem.readSize .q s.regs.rsi).toNat := by
    have member : row i ∈ list.take index := by
      apply List.mem_of_getElem? (i := i)
      rw [List.getElem?_take]
      simp [hi, pick i (by omega)]
    have h := earlier (row i) member
    change (row i).stop < (requestAt m s.regs.rsi.toNat).incoming.start at h
    rw [req] at h
    exact h
  have disjointGap (hi : index < 6) :
      (s.mem.readSize .q s.regs.rsi).toNat ≤ (s.mem.readSize .q (ptr index + 8)).toNat ∧
        (s.mem.readSize .q (s.regs.rsi + 8)).toNat < (s.mem.readSize .q (ptr index)).toNat := by
    have hd : (list.drop index).head? = some (row index) := by
      rw [List.head?_eq_getElem?, List.getElem?_drop]
      simpa using pick index hi
    have h := gap (row index) hd
    change ¬ (row index).stop < (requestAt m s.regs.rsi.toNat).incoming.start ∧
      (requestAt m s.regs.rsi.toNat).incoming.stop < (row index).start at h
    rw [req] at h
    exact ⟨Nat.le_of_not_gt h.1, h.2⟩
  have noReverse :
      (s.mem.readSize .q s.regs.rsi).toNat ≤ (s.mem.readSize .q (s.regs.rsi + 8)).toNat := by
    change ¬ (requestAt m s.regs.rsi.toNat).incoming.stop < (requestAt m s.regs.rsi.toNat).incoming.start at ordered
    rw [req] at ordered
    exact Nat.le_of_not_gt ordered
  obtain ⟨t, trace, run, len, shape, pc, live, sp, mem, status, regs⟩ :=
    run_full_ack l.code l.continuation s index admitted.image admitted.pc admitted.live
      (offset_apart os load s loans) admitted.codeCanonical admitted.continuation
      admitted.continuationCanonical cap count noReverse indexFits beforeIndex disjointGap
  have ref := reference_full_ack_gap m l.list.toNat l.request.toNat full capacity ordered
    (list.take index) (list.drop index) (List.take_append_drop index list).symm earlier gap
  refine ⟨t, trace, run, len, shape, pc, ⟨pc, sp, live, regs⟩, ?_, ?_⟩
  · have eq : (reference m l.list.toNat l.request.toNat).1 = 1 := congrArg Prod.fst ref
    exact status.trans (congrArg UInt64.toBitVec eq.symm)
  · exact (congrArg memoryBytes mem).trans (congrArg Prod.snd ref).symm

end Quic.RangesAdd.X86_64
