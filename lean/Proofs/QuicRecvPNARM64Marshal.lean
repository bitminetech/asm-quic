import Proofs.QuicRecvPNARM64Publish

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

private theorem storeLocal {os : OS} {l : Load os.profile} {g : Guest}
    (loaded : Loaded os l g) {s : State} (fr : FrameReady l g s)
    (site : Fin 70) (pc : s.pc = addr l.actualEntry (4 * site.val))
    (src : Reg) (off : Nat) (bound : off + 8 ≤ 112)
    (decoded : instAt site = some (.str .X64 src (.Offset .sp (BitVec.ofNat 64 off)))) :
    let p := addr (localStack os.profile g.machine.sp).base off
    let q := stored s p (s.readReg64 src)
    Fragment l s [storedWord (addr l.actualEntry (4 * site.val)) p] [] q ∧ FrameReady l g q := by
  let p := addr (localStack os.profile g.machine.sp).base off
  let q := stored s p (s.readReg64 src)
  have addrEq : s.readReg64 .sp + BitVec.ofNat 64 off = p := by
    change s.sp + BitVec.ofNat 64 off = _
    rw [fr.atFrame]
    rfl
  have aligned : checkRegSPAligned s .sp = true := by
    change (s.sp &&& 15#64 == 0#64) = true
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_toNat_eq
    change s.sp.toNat &&& 15 = 0
    rw [Nat.and_two_pow_sub_one_eq_mod s.sp.toNat 4, fr.atFrame]
    exact frameAligned loaded
  have writable : s.mem.canWrite (s.readReg64 .sp + BitVec.ofNat 64 off) 8 = true := by
    rw [addrEq, fr.write]
    exact frameWritable loaded bound
  have step := storeWordExec site fr.text pc src .sp (BitVec.ofNat 64 off) decoded aligned writable
  rw [addrEq] at step
  refine ⟨?_, ⟨⟨?_, fr.text.2.1, fr.text.2.2⟩, fr.atFrame, ?_⟩⟩
  · simpa [storedWord, pc, q, stored] using step
  · have member : (⟨l.actualEntry, (Linked.recvCode os.profile).bytes.length⟩ : Region) ∈
        codeRegions l := by simp [codeRegions]
    exact writeStackKeepsImage loaded _ _ member fr.text.1 (by rw [frameBytes]; exact bound) _
  · intro a
    change (s.mem.write64 p (s.readReg64 src)).canWrite a 8 = _
    simpa only [Memory.canWrite, write64Permissions] using fr.write a

private theorem movedFrame {os : OS} {l : Load os.profile} {g : Guest} {s : State}
    (fr : FrameReady l g s) (dst : BitVec 5) (value : Word) :
    FrameReady l g (moved s dst value) := by
  have stack : (moved s dst value).sp = s.sp := by
    unfold moved
    cases h : dst == 31#5 <;> simp only [State.advancePC, State.writeReg64, h, Bool.false_eq_true,
      if_false, if_true]
  have same : (moved s dst value).mem = s.mem := by
    unfold moved
    cases h : dst == 31#5 <;> simp only [State.advancePC, State.writeReg64, h, Bool.false_eq_true,
      if_false, if_true]
  have status : (moved s dst value).status = s.status := by
    unfold moved
    cases h : dst == 31#5 <;> simp only [State.advancePC, State.writeReg64, h, Bool.false_eq_true,
      if_false, if_true]
  exact ⟨readyTransport fr.text same status, stack.trans fr.atFrame,
    fun a => same.symm ▸ fr.write a⟩

def insertMarshalEvents (base fp : Address) : List Access :=
  [storedWord (addr base 200) (addr fp 96), storedWord (addr base 204) (addr fp 104),
    plain base 208, plain base 212, plain base 216]

theorem insertArguments {os : OS} {l : Load os.profile} {g : Guest}
    (loaded : Loaded os l g) {s : State} (fr : FrameReady l g s)
    (pc : s.pc = addr l.actualEntry 200) :
    let fp := (localStack os.profile g.machine.sp).base
    ∃ t, Fragment l s (insertMarshalEvents l.actualEntry fp) [] t ∧
      FrameReady l g t ∧ t.pc = addr l.actualEntry 220 ∧
      w t 0 = w s 21 ∧ w t 1 = addr fp 96 ∧ w t 2 = addr fp 104 ∧
      t.mem = (s.mem.write64 (addr fp 96) (w s 13)).write64 (addr fp 104) (w s 22) ∧
      w t 26 = w s 26 := by
  let fp := (localStack os.profile g.machine.sp).base
  let q := stored s (addr fp 96) (w s 13)
  let k := stored q (addr fp 104) (w s 22)
  have pcQ : q.pc = addr l.actualEntry 204 := advanceAt pc
  have pcK : k.pc = addr l.actualEntry 208 := advanceAt pcQ
  obtain ⟨step0, frQ⟩ := storeLocal loaded fr ⟨50, by decide⟩ pc (.gpr 13) 96
    (by decide) (by decide +kernel)
  obtain ⟨step1, frK⟩ := storeLocal loaded frQ ⟨51, by decide⟩ pcQ (.gpr 22) 104
    (by decide) (by decide +kernel)
  let q0 := moved k 0 (w s 21)
  have step2 : Fragment l k [plain l.actualEntry 208] [] q0 :=
    moveRegisterExec ⟨52, by decide⟩ frK.text pcK 0 21 (by decide +kernel)
  have fr0 := movedFrame frK 0 (w s 21)
  have p0 : q0.pc = addr l.actualEntry 212 := advanceAt pcK
  let q1 := moved q0 1 (q0.sp + 96)
  have step3 : Fragment l q0 [plain l.actualEntry 212] [] q1 :=
    addConstantExec ⟨53, by decide⟩ fr0.text p0 1 .sp 96 (by decide +kernel)
  have fr1 := movedFrame fr0 1 (q0.sp + 96)
  have p1 : q1.pc = addr l.actualEntry 216 := advanceAt p0
  let q2 := moved q1 2 (q1.sp + 104)
  have step4 : Fragment l q1 [plain l.actualEntry 216] [] q2 :=
    addConstantExec ⟨54, by decide⟩ fr1.text p1 2 .sp 104 (by decide +kernel)
  have out : w q2 26 = w s 26 :=
    (movedOther q1 2 26 (by decide) _).trans
      ((movedOther q0 1 26 (by decide) _).trans (movedOther k 0 26 (by decide) _))
  refine ⟨q2, ?_, movedFrame fr1 2 (q1.sp + 104), advanceAt p1, ?_, ?_, ?_, rfl, out⟩
  · exact (((step0.append step1).append step2).append step3).append step4
  · exact (movedOther q1 2 0 (by decide) _).trans
      ((movedOther q0 1 0 (by decide) _).trans (movedSelf k 0 (by decide) _))
  · exact (movedOther q1 2 1 (by decide) (q1.sp + 104)).trans
      ((movedSelf q0 1 (by decide) (q0.sp + 96)).trans
        (congrArg (fun a : Address => a + 96) fr0.atFrame))
  · exact (movedSelf q1 2 (by decide) (q1.sp + 104)).trans
      (congrArg (fun a : Address => a + 104) fr1.atFrame)

end Quic.RecvPN.ARM64
