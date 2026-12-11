import Proofs.QuicCidPutRISCV64Setup

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
namespace Quic.CidPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Copy (address)
open Quic.Copy.RISCV64 (scalar)
open Quic.Put24.Contract (Load)

theorem otherPC (s : RAMMachine) (pc : Address) (reg : Register)
    (notPC : reg ≠ .PC) (notNext : reg ≠ .nextPC) :
    (setPCs s pc).regs.get? reg = s.regs.get? reg := by
  simp [setPCs, read_put_other, notPC, notNext]

theorem otherReg (s : RAMMachine) (pc : Address) (reg written : Register)
    (value : RegisterType written) (notPC : reg ≠ .PC) (notNext : reg ≠ .nextPC)
    (notWritten : reg ≠ written) :
    (setRegPC s pc written value).regs.get? reg = s.regs.get? reg := by
  simp [setRegPC, read_put_other, notPC, notNext, notWritten]

theorem changedReg (s : RAMMachine) (pc : Address) (r : Register) (value : RegisterType r)
    (notPC : r ≠ .PC) : (setRegPC s pc r value).regs.get? r = some value :=
  (read_put_other _ _ _ _ notPC).trans (read_put _ _ _)

def byteValue (s : Input) (i : Nat) : BitVec 8 := s.map.byteAt (address s.src i)

def byteStored (l : Load .linuxRV) (s : Input) (now : RAMMachine) (i : Nat) : RAMMachine :=
  let next := address l.actualEntry 28
  put (patchRAM (put now .nextPC next) (s.physicalAt (address s.dst (8 + i))) (byteValue s i)) .PC next

theorem getByte {l : Load .linuxRV} {s : Input} (h : Entry l s) {now : RAMMachine}
    (stable : Stable s now) (i : Nat) (hi : i < (key l s).count)
    (atPC : now.regs.get? .PC = some (address l.actualEntry 20))
    (ptr : now.regs.get? .x10 = some (address s.src i)) :
    Executes (key l s) [event (key l s) 20 (some (address s.src i,1))] now
      (setRegPC now (address l.actualEntry 24) .x15 ((byteValue s i).zeroExtend 64)) := by
  let staged := put now .nextPC (address l.actualEntry 24)
  have value : staged.regs.get? .x10 = some (address s.src i) :=
    (read_put_other _ _ _ _ (by decide)).trans ptr
  have rx : (rX_bits (.Regidx 10)).run staged = .ok (address s.src i) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ value]
  have read := byteRead _ rx (h.sourceRead staged i (stablePut stable .nextPC _ (by decide)) hi)
  have ran := loadByteEffect staged (.Regidx 10) (.Regidx 15) (byteValue s i) _ read rfl
  refine executeAt h stable atPC (by decide) rfl ran
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)) ?_
  unfold observe
  rw [show (address l.actualEntry 20 - (key l s).entry).toNat = 20 from offsetAt _ _ (by decide)]
  simp [event, key, ptr, show sign_extend (m := 64) (0#12) = 0#64 by rfl]

theorem putByte {l : Load .linuxRV} {s : Input} (h : Entry l s) {now : RAMMachine}
    (stable : Stable s now) (i : Nat) (hi : i < (key l s).count)
    (atPC : now.regs.get? .PC = some (address l.actualEntry 24))
    (ptr : now.regs.get? .x12 = some (address s.dst (8 + i)))
    (data : now.regs.get? .x15 = some ((byteValue s i).zeroExtend 64)) :
    Executes (key l s) [event (key l s) 24 none (some (address s.dst (8 + i),1))] now
      (byteStored l s now i) := by
  let staged := put now .nextPC (address l.actualEntry 28)
  have value : staged.regs.get? .x12 = some (address s.dst (8 + i)) :=
    (read_put_other _ _ _ _ (by decide)).trans ptr
  have byte : staged.regs.get? .x15 = some ((byteValue s i).zeroExtend 64) :=
    (read_put_other _ _ _ _ (by decide)).trans data
  have rx : (rX_bits (.Regidx 12)).run staged = .ok (address s.dst (8 + i)) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ value]
  have rb : (rX_bits (.Regidx 15)).run staged = .ok ((byteValue s i).zeroExtend 64) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x15 _ byte]
  have grant := h.byteWrite staged i (stablePut stable .nextPC _ (by decide)) hi
  have ran := storeByteEffect staged (.Regidx 15) (.Regidx 12) _ _ _ rx rb grant
  have trunc : ((byteValue s i).zeroExtend 64).truncate 8 = byteValue s i := by simp
  rw [trunc] at ran
  refine executeAt h stable atPC (by decide) rfl ran (read_put _ _ _) ?_
  unfold observe
  rw [show (address l.actualEntry 24 - (key l s).entry).toNat = 24 from offsetAt _ _ (by decide)]
  simp [event, key, ptr, show sign_extend (m := 64) (0#12) = 0#64 by rfl]

structure Cursor (l : Load .linuxRV) (s : Input) (now : RAMMachine) (i n : Nat) : Prop where
  stable : Stable s now
  pc : now.regs.get? .PC = some (address l.actualEntry 18)
  src : now.regs.get? .x10 = some (address s.src i)
  dst : now.regs.get? .x12 = some (address s.dst (8 + i))
  count : now.regs.get? .x13 = some (BitVec.ofNat 64 n)

theorem initialCursor {l : Load .linuxRV} {s : Input} (h : Entry l s) :
    Cursor l s (setupFinal l s) 0 (key l s).count := by
  have f := setupFacts h 4 (by decide)
  refine ⟨stableRegPC f.1 _ .x12 _ (by decide), read_put _ _ _, ?_, ?_, ?_⟩
  · rw [setupFinal, otherReg _ _ _ _ _ (by decide) (by decide) (by decide), f.2.2.2.2]
    simp [address]
  · exact changedReg _ _ _ _ (by decide)
  · rw [setupFinal, otherReg _ _ _ _ _ (by decide) (by decide) (by decide), f.2.2.2.1]
    simp [key]

theorem byteChunk {l : Load .linuxRV} {s : Input} (h : Entry l s)
    {now : RAMMachine} {i n : Nat} (cursor : Cursor l s now i (n+1))
    (hi : i < (key l s).count) (nz : BitVec.ofNat 64 (n+1) ≠ 0) :
    ∃ next : RAMMachine, Executes (key l s) (transfer (key l s) i) now next ∧
      Cursor l s next (i+1) n ∧
      view next s.physicalAt =
        view (patchRAM now (s.physicalAt (address s.dst (8 + i))) (byteValue s i)) s.physicalAt := by
  let guardDone := setPCs now (address l.actualEntry 20)
  let loadDone := setRegPC guardDone (address l.actualEntry 24) .x15 ((byteValue s i).zeroExtend 64)
  let storeDone := byteStored l s loadDone i
  let srcDone := setRegPC storeDone (address l.actualEntry 30) .x10 (address s.src (i+1))
  let dstDone := setRegPC srcDone (address l.actualEntry 32) .x12 (address s.dst (8 + (i+1)))
  let countDone := setRegPC dstDone (address l.actualEntry 34) .x13 (BitVec.ofNat 64 n)
  let next := setPCs countDone (address l.actualEntry 18)
  have gstable := stablePC cursor.stable (address l.actualEntry 20)
  have lstable := stableRegPC gstable (address l.actualEntry 24) .x15 ((byteValue s i).zeroExtend 64) (by decide)
  have small : (key l s).count ≤ 20 := h.geometry.countBound
  have sstable : Stable s storeDone := stablePut
    (stablePatchByte (stablePut lstable .nextPC _ (by decide)) _ (show 8 + i < 32 by omega) _) .PC _ (by decide)
  have astable : Stable s srcDone := stableRegPC sstable _ .x10 _ (by decide)
  have dstable : Stable s dstDone := stableRegPC astable _ .x12 _ (by decide)
  have cstable : Stable s countDone := stableRegPC dstable _ .x13 _ (by decide)
  have storeReg (r : Register) (notPC : r ≠ .PC) (notNext : r ≠ .nextPC) (notData : r ≠ .x15) :
      storeDone.regs.get? r = now.regs.get? r := by
    simp only [storeDone, byteStored, read_put_other _ _ _ _ notPC, patchRAM,
      read_put_other _ _ _ _ notNext, loadDone, otherReg _ _ _ _ _ notPC notNext notData,
      guardDone, otherPC _ _ _ notPC notNext]
  have g : Executes (key l s) [event (key l s) 18] now guardDone := by
    have step := guard h cursor.stable _ cursor.pc cursor.count
    rw [if_neg nz] at step
    exact step
  have rd := getByte h gstable i hi (read_put _ _ _)
    ((otherPC _ _ _ (by decide) (by decide)).trans cursor.src)
  have wr := putByte h lstable i hi (read_put _ _ _)
    ((otherReg _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      ((otherPC _ _ _ (by decide) (by decide)).trans cursor.dst))
    (changedReg _ _ _ _ (by decide))
  have src : Executes (key l s) [event (key l s) 28] storeDone srcDone := by
    have step := advance h sstable 28 .x10 (address s.src i) (.inr (.inl ⟨rfl,rfl⟩)) rfl
      (read_put _ _ _) ((storeReg _ (by decide) (by decide) (by decide)).trans cursor.src)
    change Executes _ _ storeDone
      (setRegPC storeDone (address l.actualEntry 30) .x10 (address s.src i + 1#64)) at step
    rw [addressPC] at step
    exact step
  have dest : Executes (key l s) [event (key l s) 30] srcDone dstDone := by
    have step := advance h astable 30 .x12 (address s.dst (8 + i)) (.inr (.inr (.inl ⟨rfl,rfl⟩))) rfl
      (read_put _ _ _) ((otherReg _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((storeReg _ (by decide) (by decide) (by decide)).trans cursor.dst))
    have add : address s.dst (8 + i) + 1#64 = address s.dst (8 + (i+1)) := by
      rw [addressPC, Nat.add_assoc]
    change Executes _ _ srcDone
      (setRegPC srcDone (address l.actualEntry 32) .x12 (address s.dst (8 + i) + 1#64)) at step
    rw [add] at step
    exact step
  have dec : Executes (key l s) [event (key l s) 32] dstDone countDone := by
    have step := advance h dstable 32 .x13 (BitVec.ofNat 64 (n+1)) (.inr (.inr (.inr ⟨rfl,rfl⟩))) rfl
      (read_put _ _ _) ((otherReg _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((otherReg _ _ _ _ _ (by decide) (by decide) (by decide)).trans
          ((storeReg _ (by decide) (by decide) (by decide)).trans cursor.count)))
    have minus : BitVec.ofNat 64 (n+1) + (-1#64) = BitVec.ofNat 64 n := by
      rw [BitVec.ofNat_add]
      bv_omega
    change Executes _ _ dstDone
      (setRegPC dstDone (address l.actualEntry 34) .x13 (BitVec.ofNat 64 (n+1) + (-1#64))) at step
    rw [minus] at step
    exact step
  have last := back h cstable (read_put _ _ _)
  refine ⟨next, followedBy g (followedBy rd (followedBy wr (followedBy src
    (followedBy dest (followedBy dec last))))), ?_, rfl⟩
  refine ⟨stablePC cstable _, read_put _ _ _, ?_, ?_, ?_⟩
  · simp only [next, otherPC _ _ .x10 (by decide) (by decide), countDone,
      otherReg _ _ .x10 .x13 _ (by decide) (by decide) (by decide), dstDone,
      otherReg _ _ .x10 .x12 _ (by decide) (by decide) (by decide)]
    exact changedReg _ _ _ _ (by decide)
  · simp only [next, otherPC _ _ .x12 (by decide) (by decide), countDone,
      otherReg _ _ .x12 .x13 _ (by decide) (by decide) (by decide)]
    exact changedReg _ _ _ _ (by decide)
  · simp only [next, otherPC _ _ .x13 (by decide) (by decide)]
    exact changedReg _ _ _ _ (by decide)

end Quic.CidPut.RISCV64
