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

def removeMarshalEvents (base fp : Address) : List Access :=
  [plain base 140, storedWord (addr base 144) (addr fp 96), plain base 148]

theorem removeArguments {os : OS} {l : Load os.profile} {g : Guest}
    (loaded : Loaded os l g) {s : State} (fr : FrameReady l g s)
    (pc : s.pc = addr l.actualEntry 140) :
    let fp := (localStack os.profile g.machine.sp).base
    ∃ t, Fragment l s (removeMarshalEvents l.actualEntry fp) [] t ∧
      FrameReady l g t ∧ t.pc = addr l.actualEntry 152 ∧
      w t 0 = w s 21 ∧ w t 1 = addr fp 96 ∧
      t.mem = s.mem.write64 (addr fp 96) (w s 13) ∧ w t 26 = w s 26 := by
  let fp := (localStack os.profile g.machine.sp).base
  let q := moved s 0 (w s 21)
  have pcQ : q.pc = addr l.actualEntry 144 := advanceAt pc
  let k := stored q (addr fp 96) (w s 13)
  have pcK : k.pc = addr l.actualEntry 148 := advanceAt pcQ
  have step0 : Fragment l s [plain l.actualEntry 140] [] q :=
    moveRegisterExec ⟨35, by decide⟩ fr.text pc 0 21 (by decide +kernel)
  have frQ := movedFrame fr 0 (w s 21)
  obtain ⟨step1, frK⟩ := storeLocal loaded frQ ⟨36, by decide⟩ pcQ (.gpr 13) 96
    (by decide) (by decide +kernel)
  let t := moved k 1 (k.sp + 96)
  have step2 : Fragment l k [plain l.actualEntry 148] [] t :=
    addConstantExec ⟨37, by decide⟩ frK.text pcK 1 .sp 96 (by decide +kernel)
  refine ⟨t, (step0.append step1).append step2, movedFrame frK 1 (k.sp + 96),
    advanceAt pcK, ?_, ?_, rfl, ?_⟩
  · exact (movedOther k 1 0 (by decide) _).trans (movedSelf s 0 (by decide) _)
  · exact (movedSelf k 1 (by decide) _).trans
      (congrArg (fun a : Address => a + 96) frK.atFrame)
  · exact (movedOther k 1 26 (by decide) _).trans (movedOther s 0 26 (by decide) _)

theorem sameStackWords (base : Address) :
    ∀ i < 8, ∀ j < 8, addr (addr base 96) i ≠ addr (addr base 104) j := by
  intro i hi j hj eq
  rw [adjacentAdd, adjacentAdd] at eq
  have bounded : 96 + i < 2^64 ∧ 104 + j < 2^64 := by omega
  have rel := congrArg (fun a : Address => (a - base).toNat) eq
  dsimp only at rel
  rw [relativeOffset base bounded.1, relativeOffset base bounded.2] at rel
  omega

theorem marshalledInsertWords (m : Memory) (base index packet : Word) :
    let args := (m.write64 (addr base 96) index).write64 (addr base 104) packet
    args.read64 (addr base 96) = index ∧ args.read64 (addr base 104) = packet :=
  ⟨(wordOutsideWrite64 _ _ _ _ (sameStackWords base)).trans (wordOnWrite64 _ _ _),
    wordOnWrite64 _ _ _⟩

private theorem linkKeepsArg (s : State) (target : Address) (r : BitVec 5) (different : r ≠ 30#5) :
    w (branchLink s target) r = w s r := by
  simp [branchLink, State.writeReg64, State.readReg64, State.setPC, RegFile.read, RegFile.write,
    w, different]

theorem receiverInsertCall {os : OS} {l : Load os.profile} {b : Layout} {sp : Address}
    (g : Geometry l b sp) (id : Linked.identity l) {s : State}
    (ready : Ready l s) (pc : s.pc = addr l.actualEntry 220) (args : LeafArguments b s)
    (image : HasImage (Linked.insertEntry l) (Linked.insertCode os.profile) s.mem)
    (pn : s.mem.canRead (s.readReg64 .x2) 8 = true) :
    let linked := branchLink s (Linked.insertEntry l)
    let events := (Quic.RangeInsert.ARM64.callTrace (Linked.insertEntry l) linked).map insertAccess
    ∃ t, Fragment l s (plain l.actualEntry 220 :: events) (callsAt l (.bl 68) s linked) t ∧
      t.pc = addr l.actualEntry 224 ∧ t.sp = s.sp ∧ t.status = .Running ∧
      t.mem = Quic.RangeInsert.ARM64.callMemory linked ∧ w t 26 = w s 26 ∧ events.length ≤ 122 := by
  let linked := branchLink s (Linked.insertEntry l)
  obtain ⟨call, link, atLinked, memory, stack, running⟩ := insertTarget ready id pc
  have nextSpace : linked.readReg64 .x0 = b.space.base :=
    (linkKeepsArg s _ 0 (by decide)).trans args.space
  have index : linked.mem.canRead (linked.readReg64 .x1) 8 = true := by
    rw [memory]
    change s.mem.canRead (w linked 1) 8 = true
    rw [linkKeepsArg]
    · exact args.iReadable
    · decide
  have memArgs : LeafArguments b linked :=
    ⟨nextSpace, fun a fits => memory.symm ▸ args.readable a fits,
      fun a fits => memory.symm ▸ args.writable a fits, index⟩
  have nextPN : linked.mem.canRead (linked.readReg64 .x2) 8 = true := by
    rw [memory]
    change s.mem.canRead (w linked 2) 8 = true
    rw [linkKeepsArg]
    · exact pn
    · decide
  have live : linked.status = .Running := running.trans ready.2.1
  have entry := insertBoundEntry g memArgs (memory.symm ▸ image) live atLinked nextPN
  obtain ⟨t, execution, bound, tp, tsp, ts, _, tm, regs⟩ := linkedInsertCall g linked entry
  have callAt : Linked.insertCall l = addr l.actualEntry 220 := by
    have off : Linked.insertOffset os.profile = 220 := by cases os <;> decide
    simpa only [off] using Linked.insertCallAt l id
  have returnAt : t.pc = addr l.actualEntry 224 := by
    rw [tp, link, callAt, adjacentAdd]
  refine ⟨t, ?_, returnAt, tsp.trans stack, ts, tm, ?_, bound⟩
  · simpa only [List.cons_append, List.nil_append, List.append_nil] using call.append execution
  · have same := regs 26 (by decide)
    have read : w t 26 = w linked 26 := by simp only [w, State.readReg64, same]
    exact read.trans (linkKeepsArg s _ _ (by decide))

theorem receiverRemoveCall {os : OS} {l : Load os.profile} {b : Layout} {sp : Address}
    (g : Geometry l b sp) (id : Linked.identity l) {s : State}
    (ready : Ready l s) (pc : s.pc = addr l.actualEntry 152) (args : LeafArguments b s)
    (image : HasImage (Linked.removeEntry l) (Linked.removeCode os.profile) s.mem) :
    let linked := branchLink s (Linked.removeEntry l)
    let events := (Quic.RangeRemove.ARM64.callTrace (Linked.removeEntry l) linked).map removeAccess
    ∃ t, Fragment l s (plain l.actualEntry 152 :: events) (callsAt l (.bl 264) s linked) t ∧
      t.pc = addr l.actualEntry 156 ∧ t.sp = s.sp ∧ t.status = .Running ∧
      t.mem = Quic.RangeRemove.ARM64.callMemory linked ∧ w t 26 = w s 26 ∧ events.length ≤ 124 := by
  let linked := branchLink s (Linked.removeEntry l)
  obtain ⟨call, link, atLinked, memory, stack, running⟩ := removeTarget ready id pc
  have nextSpace : linked.readReg64 .x0 = b.space.base :=
    (linkKeepsArg s _ 0 (by decide)).trans args.space
  have index : linked.mem.canRead (linked.readReg64 .x1) 8 = true := by
    rw [memory]
    change s.mem.canRead (w linked 1) 8 = true
    rw [linkKeepsArg]
    · exact args.iReadable
    · decide
  have memArgs : LeafArguments b linked :=
    ⟨nextSpace, fun a fits => memory.symm ▸ args.readable a fits,
      fun a fits => memory.symm ▸ args.writable a fits, index⟩
  have live : linked.status = .Running := running.trans ready.2.1
  have entry := removeBoundEntry g memArgs (memory.symm ▸ image) live atLinked
  obtain ⟨t, execution, bound, tp, tsp, ts, _, tm, regs⟩ := linkedRemoveCall g linked entry
  have callAt : Linked.removeCall l = addr l.actualEntry 152 := by
    have off : Linked.removeOffset os.profile = 152 := by cases os <;> decide
    simpa only [off] using Linked.removeCallAt l id
  have returnAt : t.pc = addr l.actualEntry 156 := by
    rw [tp, link, callAt, adjacentAdd]
  refine ⟨t, ?_, returnAt, tsp.trans stack, ts, tm, ?_, bound⟩
  · simpa only [List.cons_append, List.nil_append, List.append_nil] using call.append execution
  · have same := regs 26 (by decide)
    have read : w t 26 = w linked 26 := by simp only [w, State.readReg64, same]
    exact read.trans (linkKeepsArg s _ _ (by decide))

end Quic.RecvPN.ARM64
