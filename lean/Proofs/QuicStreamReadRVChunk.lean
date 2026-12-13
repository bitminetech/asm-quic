import Proofs.QuicStreamReadRVCopyRange
import Proofs.QuicStreamReadTraversal

noncomputable section
namespace Quic.StreamRead.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.Baseline
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem destinationDistinct {p : Profile} {k : Public} (g : Geometry p k)
    (fits : destinationFits k.values) {i j : Nat} (hi : i < k.values.count)
    (hj : j < k.values.count)
    (eq : address (destination k).base i = address (destination k).base j) :
    i = j := by
  have valid := g.validDestination
  change k.dst.toNat + k.values.destinationExtent ≤ 2^64 at valid
  have region : destination k = ⟨address k.dst k.values.destinationStart, k.values.count⟩ := if_pos fits
  rw [region, address_add, address_add] at eq
  have same := congrArg BitVec.toNat eq
  change (address k.dst (k.values.destinationStart + i)).toNat =
    (address k.dst (k.values.destinationStart + j)).toNat at same
  unfold destinationFits at fits
  rw [address_toNat _ _ (by omega), address_toNat _ _ (by omega)] at same
  omega

theorem wordZero (w : Word) : w = 0 ↔ w.toNat = 0 := BitVec.toNat_inj.symm

theorem natSub (a b : Word) : b.toNat ≤ a.toNat → (a-b).toNat = a.toNat - b.toNat :=
  fun le => BitVec.toNat_sub_of_le le

theorem headerChecks {k : Public} {bound link : Word} (extent : k.values.arenaExtent = bound.toNat + 16) :
    headerFits k.values.arenaExtent link.toNat ↔ link ≠ 0 ∧ (link &&& 7#64) = 0#64 ∧ link ≤ bound := by
  rw [extent, maskCheck]
  change (0 < link.toNat ∧ link.toNat % 8 = 0 ∧ link.toNat + 16 ≤ bound.toNat + 16) ↔ _
  simp only [ne_eq, wordZero, BitVec.le_def]
  omega

theorem chunkChecks {k : Public} {bound remaining link len : Word}
    (extent : k.values.arenaExtent = bound.toNat + 16) (before : link ≤ bound) (next : Nat) :
    chunkFits k.values.arenaExtent link.toNat remaining.toNat ⟨next, len.toNat⟩ ↔
      len ≠ 0 ∧ len ≤ bound - link ∧ len ≤ remaining := by
  rw [extent]
  simp only [ne_eq, wordZero, BitVec.le_def, BitVec.toNat_sub_of_le before]
  change (0 < len.toNat ∧ len.toNat ≤ remaining.toNat ∧
     link.toNat + 16 + len.toNat ≤ bound.toNat + 16) ↔ _
  change link.toNat ≤ bound.toNat at before
  omega

def checkedTrace (b pointer dst skip count len : Word) (n : Nat) : List Access :=
  selectTrace b skip count len ++
    if len ≤ skip ∨ count = 0 then []
    else copyTrace b (pointer+16+skip) dst count n ++ [plain b 170 2, plain b 172 2]

theorem validChunk {l : Load .linuxRV} {s : Guest} {m : RAMMachine}
    {bound remaining link dst skip count : Word} {written : Nat}
    (h : Loaded l s) (c : Cursor l s m bound remaining link dst skip count)
    (fit : destinationFits (key l s).values)
    (output : dst = address (destination (key l s)).base written)
    (counter : written + count.toNat = (key l s).values.count)
    (skipEmpty : count = 0 → skip = 0)
    (hdr : headerFits (key l s).values.arenaExtent link.toNat)
    (chk : chunkFits (key l s).values.arenaExtent link.toNat remaining.toNat
      (metadata (read64 s) (key l s).arena link.toNat)) :
    let k := key l s
    let len := read64 s (address k.arena (link.toNat + 8))
    let next := read64 s (address k.arena link.toNat)
    let n := min count.toNat (len.toNat - skip.toNat)
    ∃ t, Executes l.actualEntry
      (headerTrace l s bound remaining link ++ checkedTrace l.actualEntry (k.arena+link) dst skip count len n)
      m t ∧ Cursor l s t bound (remaining-len) next (address dst n) (BitVec.ofNat 64 (skip.toNat-len.toNat)) (count-BitVec.ofNat 64 n) ∧
      (∀ i < n, liveByte s t (address dst i) =
        liveByte s s.machine (address k.arena (link.toNat + 16 + skip.toNat + i))) ∧
      (∀ a, (∀ i < n, a ≠ address dst i) → liveByte s t a = liveByte s m a) := by
  let k := key l s
  let len := read64 s (address k.arena (link.toNat + 8))
  let next := read64 s (address k.arena link.toNat)
  let n := min count.toNat (len.toNat - skip.toNat)
  let b := l.actualEntry
  change written + count.toNat = k.values.count at counter
  change ∃ t, Executes b (headerTrace l s bound remaining link ++
      checkedTrace b (k.arena+link) dst skip count len n) m t ∧
    Cursor l s t bound (remaining-len) next (address dst n) (BitVec.ofNat 64 (skip.toNat-len.toNat))
      (count-BitVec.ofNat 64 n) ∧
    (∀ i < n, liveByte s t (address dst i) =
      liveByte s s.machine (address k.arena (link.toNat + 16 + skip.toNat + i))) ∧
    (∀ a, (∀ i < n, a ≠ address dst i) → liveByte s t a = liveByte s m a)
  obtain ⟨notNull, aligned, before⟩ := (headerChecks c.extent).mp hdr
  obtain ⟨hasLength, room, budget⟩ := (chunkChecks c.extent before next.toNat).mp chk
  change len ≠ 0 at hasLength
  change len ≤ bound - link at room
  change len ≤ remaining at budget
  have success : headerExit l s bound remaining link = 134 := by
    change (if link = 0 then 178 else if (link &&& 7#64) ≠ 0#64 then 180 else if bound < link then 180 else
      if len = 0 then 180 else if bound - link < len then 180 else if remaining < len then 180 else 134) = _
    simp only [if_neg notNull, if_neg (not_not_intro aligned), if_neg (BitVec.not_lt.mpr before),
      if_neg hasLength, if_neg (BitVec.not_lt.mpr room), if_neg (BitVec.not_lt.mpr budget)]
  obtain ⟨head, hw, header⟩ := headerWalk h c
  have headPC : At b head 134 := by simpa only [success] using header.pc
  have headArena := (header.keep .x11 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans c.arena
  have headBound := (header.keep .x13 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans c.boundReg
  have headSkip := (header.keep .x15 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans c.skip
  have headCount := (header.keep .x16 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans c.count
  have headDst := (header.keep .x14 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans c.dst
  obtain ⟨selected, sw, select⟩ := selectWalk (len := len) h header.info headPC (header.pointer success)
    headDst headSkip headCount (header.len success)
  have selArena := (select.kept .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans headArena
  have selBound := (select.kept .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans headBound
  have selBudget := (select.kept .x10 (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans (header.remaining success)
  have selNext := (select.kept .x17 (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans (header.next success)
  by_cases nocopy : len ≤ skip ∨ count = 0
  · have zero : n = 0 := by
      rcases nocopy with whole | empty
      · exact Nat.min_eq_right (by change len.toNat ≤ skip.toNat at whole; omega) |>.trans (Nat.sub_eq_zero_of_le whole)
      · simp [n, empty]
    have skipAfter : selected.regs.get? .x15 = some (BitVec.ofNat 64 (skip.toNat-len.toNat)) := by
      rcases nocopy with whole | empty
      · have exactWord : skip-len = BitVec.ofNat 64 (skip.toNat-len.toNat) := by
          rw [← BitVec.toNat_sub_of_le whole, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        simpa only [if_pos whole, exactWord] using select.skipReg
      · have sk := skipEmpty empty
        have eq : skip = BitVec.ofNat 64 (skip.toNat-len.toNat) := by rw [sk]; simp
        by_cases whole : len ≤ skip
        · have toNat := BitVec.toNat_sub_of_le whole
          rw [← toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]
          simpa only [if_pos whole] using select.skipReg
        · exact (show selected.regs.get? .x15 = some skip from by
            simpa only [if_neg whole] using select.skipReg).trans (congrArg some eq)
    have nextPC : At b selected 90 := by simpa only [selectExit, if_pos nocopy] using select.pc
    have selDst := (select.kept .x14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans headDst
    have selCount := (select.kept .x16 (by decide) (by decide) (by decide) (by decide) (by decide)).trans headCount
    refine ⟨selected, ?_, ⟨select.info, nextPC, selArena, selBound, c.extent, selBudget, selNext, ?_,
      skipAfter, ?_⟩, ?_, ?_⟩
    · simpa only [checkedTrace, if_pos nocopy, List.append_nil] using append hw sw
    · simpa only [zero, address_zero] using selDst
    · rw [zero]
      change selected.regs.get? .x16 = some (count - 0#64)
      rwa [BitVec.sub_zero]
    · intro i hi
      omega
    · intro a _
      unfold liveByte
      rw [select.mem, header.mem]
  have short : skip < len := BitVec.not_le.mp (fun w => nocopy (Or.inl w))
  have pending : count ≠ 0 := fun w => nocopy (Or.inr w)
  have ready := select.byteReady (fun w => nocopy (Or.inl w)) pending
  have src : k.arena + link + 16 + skip = address k.arena (link.toNat + 16 + skip.toNat) := by
    unfold address
    simp only [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]
    rfl
  have positive : 0 < n := by
    have p1 : 0 < count.toNat := Nat.pos_of_ne_zero (fun w => pending ((wordZero count).mpr w))
    have p2 : skip.toNat < len.toNat := short
    change 0 < min count.toNat (len.toNat - skip.toNat)
    omega
  have loan : CopyLoan l s selected (k.arena+link+16+skip) dst count (len-skip) n := by
    refine ⟨ready, ?_, ?_, ?_, ?_⟩
    · rw [BitVec.toNat_sub_of_le (BitVec.le_of_lt short)]
    · intro i hi
      rw [src, address_add]
      have inside : link.toNat + 16 + len.toNat ≤ k.values.arenaExtent := chk.2.2
      have ar : arenaRegion k ∈ dataLoans .linuxRV k := by simp [dataLoans]
      exact scopeByte h.geometry (r := arenaRegion k) ar
        (by change link.toNat + 16 + skip.toNat + i + 1 ≤ k.values.arenaExtent
            have few : n ≤ len.toNat - skip.toNat := Nat.min_le_right _ _
            have inOrder : skip.toNat ≤ len.toNat := BitVec.le_of_lt short
            omega)
    · intro i hi
      rw [output, address_add]
      exact destination_address h.geometry fit (show written + i < k.values.count by
        have nbound : n ≤ count.toNat := Nat.min_le_left _ _
        omega)
    · intro i hi j hj eq
      rw [output, address_add, address_add] at eq
      have nbound : n ≤ count.toNat := Nat.min_le_left _ _
      have same := destinationDistinct h.geometry fit (show written + i < k.values.count by omega)
        (show written + j < k.values.count by omega) eq
      omega
  obtain ⟨copied, cw, copy⟩ := copyRange h loan positive
  let mid := advance b copied 170 2 .x15 0
  let t := jump b mid 90
  have fm : Stable s mid := copy.info.advance _ _ _ _ _ (by simp [ScratchRegister])
  have finish := append (site170 h copy.info.framed copy.pc) (site172 h fm.framed (advancePC _ _ _ _ _ _))
  have kept (r : Register) (p : r ≠ .PC) (next : r ≠ .nextPC) (x15 : r ≠ .x15) :
      t.regs.get? r = copied.regs.get? r :=
    (branchKeep p next).trans (advanceKeep _ p next x15)
  have stable (r : Register) (p : r ≠ .PC) (next : r ≠ .nextPC)
      (x5 : r ≠ .x5) (x6 : r ≠ .x6) (x12 : r ≠ .x12) (x14 : r ≠ .x14)
      (x15 : r ≠ .x15) (x16 : r ≠ .x16) :
      t.regs.get? r = selected.regs.get? r :=
    (kept r p next x15).trans (copy.kept r p next x5 x6 x12 x14 x16)
  refine ⟨t, ?_, ⟨fm.jump _ _, jumpPC _ _ _, ?_, ?_, c.extent, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa only [checkedTrace, if_neg nocopy, List.append_assoc] using append hw (append sw (append cw finish))
  · exact (stable _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans selArena
  · exact (stable _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans selBound
  · exact (stable _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans selBudget
  · exact (stable _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans selNext
  · exact (kept _ (by decide) (by decide) (by decide)).trans copy.dstReg
  · have zero : BitVec.ofNat 64 (skip.toNat-len.toNat) = 0 := by
      have le : skip.toNat ≤ len.toNat := BitVec.le_of_lt short
      rw [Nat.sub_eq_zero_of_le le]
      rfl
    rw [zero]
    exact (branchKeep (by decide) (by decide)).trans (advanceRead _ (by decide))
  · exact (kept _ (by decide) (by decide) (by decide)).trans copy.countReg
  · intro i hi
    have got := copy.bytes i hi
    rw [src, address_add] at got
    exact got
  · intro a apart
    change liveByte s copied a = _
    rw [copy.untouched _ apart]
    unfold liveByte
    rw [select.mem, header.mem]

end Quic.StreamRead.RISCV64
