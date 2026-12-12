import Expected.QuicIdleResetRISCV64Finish
import Proofs.QuicIdleResetRISCV64Ping
import Proofs.QuicPut24RISCV64

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriodUncapped (apart extent connectionSize)

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

theorem memPatchEq (s t : RAMMachine) (a v : Word) (h : s.mem = t.mem) :
    (patchWord s a v).mem = (patchWord t a v).mem := by
  unfold patchWord
  generalize List.range 8 = bytes
  induction bytes generalizing s t with
  | nil => exact h
  | cons i tail step =>
    apply step
    change s.mem.insert _ _ = t.mem.insert _ _
    rw [h]

private theorem timerAligned (c : Invocation) (ext : extent c.conn connectionSize)
    (n : Nat) (multiple : n % 8 = 0) : (address c.conn n).toNat % 8 = 0 := by
  have align := ext.1
  simp only [address,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

private theorem timerSlotNE (c : Invocation) (sep : apart c.conn connectionSize (frameBase c) 64)
    (off n : Nat) (offBound : off < connectionSize) (slotBound : n < 7) :
    address c.conn off ≠ slot c n :=
  sep off offBound (8*n) (by omega)

private theorem savedAfterTimer (c : Invocation) (e : Entry c) (s : RAMMachine) (a v : Word)
    (allowed : a ∈ writeLocations c) (disjoint : ∀ n < 4, a ≠ slot c n) (saved : Saved c s) :
    Saved c (patchWord s (c.physical a) v) := by
  intro b x h
  have existsSlot : ∃ n < 4, b = slot c n := by
    simp only [firstWords,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with h | h | h | h
    · exact ⟨0, by decide, h.1⟩
    · exact ⟨1, by decide, h.1⟩
    · exact ⟨2, by decide, h.1⟩
    · exact ⟨3, by decide, h.1⟩
  obtain ⟨n, hn, rfl⟩ := existsSlot
  exact (mappedWriteOther c e s a (slot c n) v allowed (localSlot c n (by omega)) (disjoint n hn)).trans
    (saved _ _ h)

private theorem savedTransport {c : Invocation} {s t : RAMMachine} (h : t.mem = s.mem)
    (saved : Saved c s) : Saved c t :=
  fun a v member => (mappedMemEq c t s a h).trans (saved a v member)

private theorem storeRegs (c : Invocation) (s : RAMMachine) (j : Nat) (a v : Word)
    (reg : Register) (npc : reg ≠ .PC) (nn : reg ≠ .nextPC) :
    (doneStore c s j a v).regs.get? reg = s.regs.get? reg := by
  simp only [doneStore, staged, read_put_other _ _ _ _ npc, wordRegs, read_put_other _ _ _ _ nn]

theorem finish_equal : FinishExpected := by
  intro c e connExt sep s idle fs pc sp deadline saved
  let addr := c.conn + 2047
  let ping := checkedPing (inputs c).clockUs (inputs c).keepAliveMs
  let a := doneReg c s 48 .x10 c.conn
  have loadConn := stackLoad c e s fs 48 0x00813503 1 8 (r 10) .x10 c.conn c.conn (by decide)
    rfl pc sp rfl (saved _ _ (by simp [firstWords])) rfl (by decide) (by simp [preserved,ScratchRegister])
  let b := doneReg c a 49 .x13 addr
  have addPtr := addImmediateStep c e a loadConn.2 49 0x7ff50693 2047 (r 10) (r 13) .x13
    c.conn addr rfl (regNext c s 48 .x10 _)
    (readX10 _ _ (stageReg c a 49 .x10 (by decide) _ (regValue c s 48 .x10 _ (by decide))))
    rfl (by decide) (by simp [preserved,ScratchRegister])
  have b13 := regValue c a 49 .x13 addr (by decide)
  have b5 : b.regs.get? .x5 = some idle := by
    simp (disch := decide) only [b,a,doneReg,staged,read_put_other]
    exact deadline
  have bSP : b.regs.get? .x2 = some (frameBase c) := by
    simp (disch := decide) only [b,a,doneReg,staged,read_put_other]
    exact sp
  have idleW : idleLocation c ∈ writeLocations c := by simp [writeLocations,idleLocation]
  have pingW : pingLocation c ∈ writeLocations c := by simp [writeLocations,pingLocation]
  have idleNE : ∀ n < 4, idleLocation c ≠ slot c n :=
    fun n hn => timerSlotNE c sep 0x908 n (by decide) (by omega)
  have pingNE : ∀ n < 4, pingLocation c ≠ slot c n :=
    fun n hn => timerSlotNE c sep 0x928 n (by decide) (by omega)
  let d := doneStore c b 50 (idleLocation c) idle
  have writeIdle := storeStep c e b addPtr.2 50 0x1056b4a3 265 (r 5) (r 13) idle addr (idleLocation c)
    rfl (regNext c a 49 .x13 _) (addressAdd c.conn 2047 265) (readX13 _ _ b13)
    (readX13 _ _ (stageReg c b 50 .x13 (by decide) _ b13))
    (readX5 _ _ (stageReg c b 50 .x5 (by decide) _ b5)) idleW (timerAligned c connExt 0x908 (by decide))
  have savedD : Saved c d := savedTransport rfl (savedAfterTimer c e s _ _ idleW idleNE saved)
  have dSP := (storeRegs c b 50 (idleLocation c) idle .x2 (by decide) (by decide)).trans bSP
  have d13 := (storeRegs c b 50 (idleLocation c) idle .x13 (by decide) (by decide)).trans b13
  obtain ⟨g,run,fg,mg,pg,g5,gSP,g13⟩ := ping_equal c e d writeIdle.2
    (read_put _ _ _) dSP (savedD _ _ (by simp [firstWords])) (savedD _ _ (by simp [firstWords]))
  let k := doneStore c g 72 (pingLocation c) ping
  have writePing := storeStep c e g fg 72 0x1256b4a3 297 (r 5) (r 13) ping addr (pingLocation c)
    rfl pg (addressAdd c.conn 2047 297) (readX13 _ _ (g13.trans d13))
    (readX13 _ _ (stageReg c g 72 .x13 (by decide) _ (g13.trans d13)))
    (readX5 _ _ (stageReg c g 72 .x5 (by decide) _ g5)) pingW (timerAligned c connExt 0x928 (by decide))
  have memK : k.mem = (timerMemory c s idle ping).mem := memPatchEq g d _ _ mg
  have savedK : Saved c k := savedAfterTimer c e g _ _ pingW pingNE (savedTransport mg savedD)
  have kSP := (storeRegs c g 72 (pingLocation c) ping .x2 (by decide) (by decide)).trans gSP
  let m := doneReg c k 73 .x10 0
  have clear := addImmediateStep c e k writePing.2 73 0x00000513 0 (r 0) (r 10) .x10 0 0 rfl
    (read_put _ _ _) rfl rfl (by decide) (by simp [preserved,ScratchRegister])
  have mSP := (regOther c k 73 .x10 0 .x2 (by decide) (by decide) (by decide)).trans kSP
  let n := doneReg c m 74 .x1 c.returnPC
  have link := stackLoad c e m clear.2 74 0x00013083 0 0 (r 1) .x1 c.returnPC c.returnPC (by decide)
    rfl (regNext c k 73 .x10 0) mSP rfl (savedK _ _ (by simp [firstWords]))
    rfl (by decide) (by simp [preserved,ScratchRegister])
  have nSP := (regOther c m 74 .x1 c.returnPC .x2 (by decide) (by decide) (by decide)).trans mSP
  let q := doneReg c n 75 .x2 c.stack
  have stackBack : frameBase c + (64 : BitVec 12).signExtend 64 = c.stack := by
    change c.stack - 64#64 + 64#64 = c.stack
    exact BitVec.sub_add_cancel _ _
  have restore := addImmediateStep c e n link.2 75 0x04010113 64 (r 2) (r 2) .x2 (frameBase c) c.stack
    rfl (regNext c m 74 .x1 c.returnPC) (readX2 _ _ (stageReg c n 75 .x2 (by decide) _ nSP))
    (by rw [stackBack]; rfl) (by decide) (by simp [preserved,ScratchRegister])
  let z := staged c q 76
  have fz : Frame c z := frameReg restore.2 .nextPC _ (by simp [preserved,ScratchRegister])
  have qRA := (regOther c n 75 .x2 c.stack .x1 (by decide) (by decide) (by decide)).trans
    (regValue c m 74 .x1 c.returnPC (by decide))
  have cpu := e.cpu z fz
  have execution := Quic.Put24.RISCV64.return_to_link z c.returnPC (address c.base 308)
    (stageReg c q 76 .x1 (by decide) _ qRA) (read_put _ _ _) e.returnAlign cpu.1 cpu.2.noLanding
  let t := put (put z .nextPC c.returnPC) .PC c.returnPC
  have pcQ := regNext c n 75 .x2 c.stack
  have final := fetched_word c.mapping q (put z .nextPC c.returnPC) c.base 76 _ c.returnPC
    (plain c 304) rfl pcQ (codeEven c e 76) (e.fetch q restore.2 76 _ rfl)
    (e.cpu q restore.2).1 (e.cpu q restore.2).2
    (by change (q.regs.get? .PC).bind _ = _; rw [pcQ]; rfl) execution (read_put _ _ _)
  have ft : Frame c t := frameReg (frameReg fz .nextPC _ (by simp [preserved,ScratchRegister]))
    .PC _ (by simp [preserved,ScratchRegister])
  refine ⟨t, ?_, ft, memK, read_put _ _ _, ?_, ?_, ?_⟩
  · simpa only [finishTrace,List.append_assoc] using
      join loadConn.1 (join addPtr.1 (join writeIdle.1
        (join run (join writePing.1 (join clear.1 (join link.1 (join restore.1 final)))))))
  · simp (disch := decide) only [t,z,staged,read_put_other]
    exact qRA
  · simp (disch := decide) only [t,z,staged,read_put_other]
    exact regValue c n 75 .x2 c.stack (by decide)
  · simp (disch := decide) only [t,z,q,n,m,doneReg,staged,read_put_other,read_put]

end Quic.IdleReset.RISCV64
