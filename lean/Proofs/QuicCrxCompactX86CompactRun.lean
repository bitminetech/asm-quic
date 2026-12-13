import Proofs.QuicCrxCompactX86Prepared

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

def compactIntermediate (k : Public) (m : Bytes) (origin take : Word) (length : Nat) : Bytes :=
  payloadView (headerView m k.space (origin + take)) k.block take.toNat length

def compactTrace (k : Public) (m : Bytes) (origin take : Word) (n length : Nat) : List Observation :=
  publishTrace k.entry k.space ++ prepTrace k.entry ++
  copyTrace k.entry (offset k.block take.toNat) k.block 0 length ++
  rewriteTrace k.entry k.space take n (compactIntermediate k m origin take length)

theorem compactRun {os : OS} {l : Load os.profile} {s u : State}
    (entry : Entered (machine os) l s) (uReady : Prepared l.actualEntry s u)
    (start : validationSite (inputState s) = 175)
    (n length : Nat) (count : inputCount s = n+1) (small : n ≤ 3)
    (positive : 0 < (inputTaken s).toNat)
    (limit : (inputTaken s).toNat + length ≤ Quic.Reference.CrxCompact.capacity)
    (len : Quic.Reference.CrxCompact.endOf (inputState s).ranges = (inputTaken s).toNat + length) :
    let k := key l s
    ∃ t, Chain ((machine os).step l) u
      (compactTrace k s.cpu.mem.read (inputOrigin s) (inputTaken s) n length) t ∧
      t.cpu.rip = offset k.entry 330 ∧
      t.cpu.mem.read = rewriteView k.space (inputTaken s) n
        (compactIntermediate k s.cpu.mem.read (inputOrigin s) (inputTaken s) length) ∧
      t.cpu.ms = none ∧ Image k.entry t ∧ frame s t := by
  let k := key l s
  let orig := inputOrigin s
  let taken := inputTaken s
  let middle := compactIntermediate k s.cpu.mem.read orig taken length
  have uImage := frameImage entry.1.image uReady.mem uReady.frame
  have uRegs := frameRegs uReady.frame
  have uPC := uReady.pc.trans (congrArg (offset l.actualEntry) start)
  obtain ⟨a, arun, apc, ar, am, alive, ai, af⟩ := publishHeader entry uReady.live uImage uPC uRegs.1
  have atake : a.cpu.regs.r9 = taken := by rw [ar]; exact uReady.taken
  have ac : a.cpu.regs.r8.toNat = n+1 := by rw [ar]; exact uReady.count.trans count
  have am' : a.cpu.mem.read = headerView s.cpu.mem.read k.space (orig+taken) := by
    rw [am, uReady.mem, uRegs.1, uReady.origin, uReady.taken]
    rfl
  obtain ⟨b, brun, bpc, br, bm, blive, bf⟩ := copyPrepare entry alive ai apc
  have bTake : b.cpu.regs.r9 = taken := by rw [br]; exact atake
  have bBlock : b.cpu.regs.rsi = k.block := by rw [br, ar]; exact uRegs.2
  have bSrc : b.cpu.regs.r11 = offset k.block taken.toNat := by
    rw [br, ar, uRegs.2, uReady.taken]
    simp [offset, k, key]
    rfl
  have bLen : b.cpu.regs.rdx.toNat = length := by
    have endWord := (uReady.endOfRanges start).trans len
    rw [br, ar, uReady.taken]
    change (u.cpu.regs.rdx - taken).toNat = length
    have below : taken.toNat ≤ u.cpu.regs.rdx.toNat := by rw [endWord]; exact Nat.le_add_right _ _
    rw [BitVec.toNat_sub_of_le below, endWord]
    change taken.toNat + length - taken.toNat = length
    exact Nat.add_sub_cancel_left _ _
  obtain ⟨c, crun, cpc, clive, ci, cc, ct, cm, cf⟩ := copyPayload entry blive
    (frameImage ai bm bf) bpc taken.toNat length positive limit (by rw [br]) bLen bBlock bSrc
  have cFrame := frameTrans uReady.frame (frameTrans af (frameTrans bf cf))
  have cCount : c.cpu.regs.r8 = BitVec.ofNat 64 (n+1) := by
    apply BitVec.eq_of_toNat_eq
    rw [cc, br]
    exact ac.trans (by simp [Nat.mod_eq_of_lt (by omega : n+1 < 2^64)])
  have cMem : c.cpu.mem.read = middle := by rw [cm, bm, am']; rfl
  have cTake : c.cpu.regs.r9 = taken := ct.trans bTake
  obtain ⟨t, trun, tpc, tm, tlive, ti, tf⟩ :=
    rewriteRanges entry clive ci cpc (frameRegs cFrame).1 n small cCount
  rw [cTake, cMem] at trun tm
  rw [uRegs.1] at arun
  refine ⟨t, ?_, tpc, tm, tlive, ti, frameTrans cFrame tf⟩
  exact chainAppend (chainAppend (chainAppend arun brun) crun) trun

end Quic.CrxCompact.X86_64
