import Proofs.QuicStreamReadRVSelect

noncomputable section
namespace Quic.StreamRead.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def copyTrace (b src dst count : Word) : Nat → List Access
  | 0 => []
  | n+1 => byteTrace b src dst count ++ copyTrace b (src+1) (dst+1) (count-1) n

structure CopyLoan (l : Load .linuxRV) (s : Guest) (m : RAMMachine)
    (src dst count length : Word) (n : Nat) : Prop where
  ready : ByteReady l.actualEntry s m src dst count length
  size : n = min count.toNat length.toNat
  source : ∀ i < n, ReadScope (key l s) (address src i) 1
  target : ∀ i < n, (destinationRegion (key l s)).Contains (address dst i)
  distinct : ∀ i < n, ∀ j < n, address dst i = address dst j → i = j

structure CopyResult (l : Load .linuxRV) (s : Guest) (m t : RAMMachine)
    (src dst count : Word) (n : Nat) : Prop where
  info : Stable s t
  pc : At l.actualEntry t 170
  dstReg : t.regs.get? .x14 = some (address dst n)
  countReg : t.regs.get? .x16 = some (count - BitVec.ofNat 64 n)
  kept : ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x6 → r ≠ .x12 →
    r ≠ .x14 → r ≠ .x16 → t.regs.get? r = m.regs.get? r
  bytes : ∀ i < n, liveByte s t (address dst i) = liveByte s s.machine (address src i)
  untouched : ∀ a, (∀ i < n, a ≠ address dst i) → liveByte s t a = liveByte s m a

private theorem wordDec {a : Word} (nonzero : 0 < a.toNat) : (a - 1).toNat = a.toNat - 1 := by
  change (a - 1#64).toNat = a.toNat - 1
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have bound := a.isLt
  omega

private theorem increment (a : Word) (i : Nat) : address (a + 1) i = address a (i+1) := by
  simpa [address, Nat.add_comm 1] using address_add a 1 i

theorem copyRange {l : Load .linuxRV} {s : Guest} {m : RAMMachine} {src dst count length : Word}
    {n : Nat} (h : Loaded l s) (loan : CopyLoan l s m src dst count length n) (positive : 0 < n) :
    ∃ t, Executes l.actualEntry (copyTrace l.actualEntry src dst count n) m t ∧
      CopyResult l s m t src dst count n := by
  induction n generalizing m src dst count length with
  | zero => omega
  | succ n ih =>
    have sc : ReadScope (key l s) src 1 := by simpa [address_zero] using loan.source 0 (by omega)
    have tgt : (destinationRegion (key l s)).Contains dst := by
      simpa [address_zero] using loan.target 0 (by omega)
    obtain ⟨u, w, one⟩ := byteWalk h loan.ready sc tgt
    have size := loan.size
    have requestPos : 0 < count.toNat := by omega
    have chunkPos : 0 < length.toNat := by omega
    have afterCount := wordDec requestPos
    have afterLen := wordDec chunkPos
    have onDst : liveByte s u dst = liveByte s s.machine src := by
      unfold liveByte
      rw [one.mem]
      exact writeMappedByte s m dst _
    have outside (a : Word) (apart : a ≠ dst) : liveByte s u a = liveByte s m a := by
      unfold liveByte
      rw [one.mem]
      exact writeMappedOutside h m _ tgt apart
    by_cases empty : n = 0
    · subst n
      have last : (count-1 = 0) ∨ (length-1 = 0) := by
        by_cases rc : count.toNat = 1
        · left
          apply BitVec.eq_of_toNat_eq
          rw [afterCount, rc]
          rfl
        · right
          have lc : length.toNat = 1 := by omega
          apply BitVec.eq_of_toNat_eq
          rw [afterLen, lc]
          rfl
      have pc : At l.actualEntry u 170 := by
        rcases last with done | done
        · simpa only [byteExit, if_pos done] using one.pc
        · by_cases rc : count - 1 = 0
          · simpa only [byteExit, if_pos rc] using one.pc
          · simpa only [byteExit, if_neg rc, if_pos done] using one.pc
      refine ⟨u, ?_, one.info, pc, one.dstReg, one.countReg, one.keep, ?_, ?_⟩
      · simpa only [copyTrace, List.append_nil] using w
      · intro i hi
        have zero : i = 0 := by omega
        simpa only [zero, address_zero] using onDst
      · intro a apart
        exact outside a (by simpa only [address_zero] using apart 0 (by decide))
    have rc : count - 1 ≠ 0 := by
      intro eq
      have zero := congrArg BitVec.toNat eq
      rw [afterCount] at zero
      change count.toNat - 1 = 0 at zero
      omega
    have lc : length - 1 ≠ 0 := by
      intro eq
      have zero := congrArg BitVec.toNat eq
      rw [afterLen] at zero
      change length.toNat - 1 = 0 at zero
      omega
    have tailPC : At l.actualEntry u 148 := by
      simpa only [byteExit, if_neg rc, if_neg lc] using one.pc
    have tailLoan : CopyLoan l s u (src+1) (dst+1) (count-1) (length-1) n := by
      refine ⟨⟨one.info, tailPC, one.srcReg, one.dstReg, one.countReg, one.len rc⟩, ?_, ?_, ?_, ?_⟩
      · rw [afterCount, afterLen]
        omega
      · intro i hi
        rw [increment]
        exact loan.source _ (by omega)
      · intro i hi
        rw [increment]
        exact loan.target _ (by omega)
      · intro i hi j hj eq
        rw [increment, increment] at eq
        have same := loan.distinct _ (by omega) _ (by omega) eq
        omega
    obtain ⟨t, ws, tail⟩ := ih tailLoan (by omega)
    refine ⟨t, append w ws, tail.info, tail.pc, ?_, ?_, ?_, ?_, ?_⟩
    · rw [tail.dstReg, increment, Nat.add_comm n 1]
    · rw [tail.countReg, BitVec.ofNat_add]
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]
      apply congrArg (fun x : Word => some (count+x))
      exact BitVec.add_comm (- (1 : Word)) (-BitVec.ofNat 64 n)
    · intro r pc next x5 x6 x12 x14 x16
      exact (tail.kept r pc next x5 x6 x12 x14 x16).trans (one.keep r pc next x5 x6 x12 x14 x16)
    · intro i hi
      cases i with
      | zero =>
        simp only [address_zero]
        rw [tail.untouched _ (fun j hj => ?_)]
        · exact onDst
        · rw [increment]
          intro eq
          have same := loan.distinct 0 (by omega) (j+1) (by omega) (by simpa only [address_zero] using eq)
          omega
      | succ i =>
        have copied := tail.bytes i (by omega)
        rw [increment, increment] at copied
        simpa only [Nat.succ_eq_add_one] using copied
    · intro a apart
      rw [tail.untouched _ (fun i hi => ?_)]
      · exact outside a (by simpa only [address_zero] using apart 0 (by omega))
      · rw [increment]
        exact apart _ (by omega)

end Quic.StreamRead.RISCV64
