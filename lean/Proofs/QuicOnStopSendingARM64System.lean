import Proofs.QuicOnStopSendingARM64Execute


namespace Quic.OnStopSending.ARM64

open Arm64
open Quic.Baseline Quic.OnStopSending.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.StreamFree.Registered (subinside)
open Quic.StreamDrop.ARM64 (FullSteps)
open Quic.StreamDrop.Registered (inScope)
open Quic.HeapFree.Registered (Access)

set_option linter.unusedSimpArgs false

def LocalWrites (p : Profile) (b : Buffers) (event : Event) :=
  ∀ v n, (.write,v,n) ∈ event.data → ∀ i < n, Writable p b (v + BitVec.ofNat 64 i)

theorem localWrites {event : Event} (e : Loaded load a)
    (ok : inScope os.profile (a.b.drop os.profile) event) :
    LocalWrites os.profile a.b event := by
  intro v n mem i hi
  have g := e.geometry
  apply g.write_byte _ hi
  right
  rcases ok with h|h
  · exact (h.2 (.write,v,n) mem : inside a.b.arena v n ∨
      inside ((a.b.drop os.profile).stackWrite os.profile) v n).imp id
        (fun st => subinside g.innerScratch (subinside g.dropWrite.1 st))
  · exact (h.2 (.write,v,n) mem : inside a.b.arena v n ∨
      inside ((a.b.receiver os.profile).stackWrite os.profile) v n).imp id
        (fun st => subinside g.innerScratch (subinside g.dropWrite.2 st))

def Stable (p : Profile) (b : Buffers) (s t : State) :=
  Quic.StreamDrop.ARM64.MemoryFrame (Writable p b) s.mem t.mem ∧
    (t.tpidrEl0,t.fpsr) = (s.tpidrEl0,s.fpsr)

theorem unchanged {p : Profile} {b : Buffers} {s t : State}
    (same : (t.mem,t.tpidrEl0,t.fpsr) = (s.mem,s.tpidrEl0,s.fpsr)) : Stable p b s t := by
  unfold Stable
  have mem : t.mem = s.mem := congrArg Prod.fst same
  rw [mem]
  exact ⟨Quic.StreamDrop.ARM64.MemoryFrame.refl _ _,congrArg Prod.snd same⟩

private def noStore : Instr → Bool
  | .ldr _ _ _ _ _ | .cbz _ _ _ _ | .addSubShift _ _ _ _ _ _ _ | .addSubImm _ _ _ _ _ _
  | .dataProc1 _ _ _ _ | .dataProc2 _ _ _ _ _ | .moveWide _ _ _ _ _ | .bCond _ _ |
    .logicalShift _ _ _ _ _ _ _ | .b _ | .condSelect _ _ _ _ _ _ | .ret _ | .bl _ | .logicalImm _ _ _ _ _ | .ldp _ _ _ _ _ => true
  | _ => false

private theorem quiet (pr : Program) (s : State) (ins : Instr) (known : noStore ins = true) :
    let t := pr.evalInst ins s
    (t.mem,t.tpidrEl0,t.fpsr) = (s.mem,s.tpidrEl0,s.fpsr) := by
  cases ins <;> simp only [noStore,Bool.false_eq_true] at known
  all_goals simp only [Program.evalInst,execInstWithSvc,execLogicalImm,execLdp,
    execLdr,execAddSubImm,execAddSubShift,execMoveWide,execDataProc1,execDataProc2,
    execLogicalShift,execCondSelect,execInst,evalAddSub,State.setMem,
    State.setStatus,State.writeReg,State.writeReg64,State.setPState,State.advancePC,
    State.setPC]
  all_goals try rfl
  all_goals (repeat' split <;> try rfl)

set_option maxHeartbeats 490000 in
theorem heapStable {p : Profile} {b : Buffers} (base : Address) (s : State)
    (i : Fin Quic.HeapFree.ARM64.words.length) (ok : LocalWrites p b (Quic.HeapFree.ARM64.observe base i.val s)) :
    Stable p b s ((Quic.HeapFree.ARM64.program base).evalInst
      (Quic.HeapFree.ARM64.instructions[i.val]'(by exact i.isLt)) s) := by
  by_cases pos : i.val ∈ [16, 33, 35, 39, 40, 46, 48, 50, 52, 56, 57]
  case neg =>
    apply unchanged
    apply quiet
    have checked : (List.range 60).all (fun j => [16, 33, 35, 39, 40, 46, 48, 50, 52, 56, 57].contains j ||
        noStore Quic.HeapFree.ARM64.instructions[j]!) = true := by decide +kernel
    have bound : i.val < 60 := i.isLt
    have hit := List.all_eq_true.mp checked _ (List.mem_range.mpr bound)
    have no : [16, 33, 35, 39, 40, 46, 48, 50, 52, 56, 57].contains i.val = false := by simpa using pos
    simpa only [no,Bool.false_or,List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i.val < Quic.HeapFree.ARM64.instructions.length from i.isLt),
      Option.getD_some] using hit
  have word (a : Address) (v : Address) (fit : ∀ i < 8, Writable p b (a + BitVec.ofNat 64 i)) :
      Quic.StreamDrop.ARM64.MemoryFrame (Writable p b) s.mem (s.mem.write64 a v) :=
    Quic.StreamDrop.ARM64.MemoryFrame.word _ _ _ fit
  have word32 (a : Address) (v : BitVec 32) (fit : ∀ i < 4, Writable p b (a + BitVec.ofNat 64 i)) :
      Quic.StreamDrop.ARM64.MemoryFrame (Writable p b) s.mem (s.mem.write32 a v) :=
    Quic.StreamDrop.ARM64.MemoryFrame.word32 _ _ _ fit
  have pair (a x y : Address) (fit : ∀ i < 16, Writable p b (a + BitVec.ofNat 64 i)) :
      Quic.StreamDrop.ARM64.MemoryFrame (Writable p b) s.mem ((s.mem.write64 a x).write64 (a+8#64) y) := by
    apply (word a x (fun i hi => fit i (by omega))).trans
    apply Quic.StreamDrop.ARM64.MemoryFrame.word
    intro j hj
    rw [BitVec.add_assoc]
    have h := fit (8+j) (by omega)
    rw [BitVec.ofNat_add] at h
    exact h
  obtain ⟨i, hi⟩ := i
  simp only [List.mem_cons,List.not_mem_nil,or_false] at pos
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := pos
  all_goals
    simp only [Fin.val_mk,Quic.HeapFree.ARM64.instructions,List.getElem_cons_zero,
      List.getElem_cons_succ,Program.evalInst,execInstWithSvc,execStp,
      execStr,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,
      BitVec.add_zero,Memory.writeSized,State.setStatus,State.setMem,State.advancePC,
      State.readReg64,Bool.false_eq_true,extendVal,BitVec.setWidth_eq,decide_false,Bool.not_false,Bool.not_true,if_false,if_true]
    simp
    repeat' split
    all_goals
      refine ⟨?_,?_⟩
      first
      | with_reducible apply Quic.StreamDrop.ARM64.MemoryFrame.refl
      | with_reducible apply pair
      | with_reducible apply word
      | with_reducible apply word32
      | skip
    all_goals try with_reducible rfl
    all_goals try rw [show s.sp + 18446744073709551568#64 = s.sp - 48 by bv_omega]
    all_goals exact ok _ _ List.mem_cons_self

set_option maxHeartbeats 490000 in
theorem releaseStable {p : Profile} {b : Buffers} (base : Address) (s : State)
    (i : Fin Quic.StreamDrop.ARM64.words.length) (ok : LocalWrites p b (Quic.StreamDrop.ARM64.observe base i.val s)) :
    Stable p b s ((Quic.StreamDrop.ARM64.program base).evalInst
      (Quic.StreamDrop.ARM64.instructions[i.val]'(by exact i.isLt)) s) := by
  by_cases pos : i.val ∈ [0, 4, 11, 12, 16, 17, 23]
  case neg =>
    apply unchanged
    apply quiet
    have checked : (List.range 29).all (fun j => [0, 4, 11, 12, 16, 17, 23].contains j ||
        noStore Quic.StreamDrop.ARM64.instructions[j]!) = true := by decide +kernel
    have bound : i.val < 29 := i.isLt
    have hit := List.all_eq_true.mp checked _ (List.mem_range.mpr bound)
    have no : [0, 4, 11, 12, 16, 17, 23].contains i.val = false := by simpa using pos
    simpa only [no,Bool.false_or,List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i.val < Quic.StreamDrop.ARM64.instructions.length from i.isLt),
      Option.getD_some] using hit
  have word (a : Address) (v : Address) (fit : ∀ i < 8, Writable p b (a + BitVec.ofNat 64 i)) :
      Quic.StreamDrop.ARM64.MemoryFrame (Writable p b) s.mem (s.mem.write64 a v) :=
    Quic.StreamDrop.ARM64.MemoryFrame.word _ _ _ fit
  have word32 (a : Address) (v : BitVec 32) (fit : ∀ i < 4, Writable p b (a + BitVec.ofNat 64 i)) :
      Quic.StreamDrop.ARM64.MemoryFrame (Writable p b) s.mem (s.mem.write32 a v) :=
    Quic.StreamDrop.ARM64.MemoryFrame.word32 _ _ _ fit
  have pair (a x y : Address) (fit : ∀ i < 16, Writable p b (a + BitVec.ofNat 64 i)) :
      Quic.StreamDrop.ARM64.MemoryFrame (Writable p b) s.mem ((s.mem.write64 a x).write64 (a+8#64) y) := by
    apply (word a x (fun i hi => fit i (by omega))).trans
    apply Quic.StreamDrop.ARM64.MemoryFrame.word
    intro j hj
    rw [BitVec.add_assoc]
    have h := fit (8+j) (by omega)
    rw [BitVec.ofNat_add] at h
    exact h
  obtain ⟨i, hi⟩ := i
  simp only [List.mem_cons,List.not_mem_nil,or_false] at pos
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := pos
  all_goals
    simp only [Fin.val_mk,Quic.StreamDrop.ARM64.instructions,List.getElem_cons_zero,
      List.getElem_cons_succ,Program.evalInst,execInstWithSvc,execStp,
      execStr,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,
      BitVec.add_zero,Memory.writeSized,State.setStatus,State.setMem,State.advancePC,
      State.readReg64,Bool.false_eq_true,extendVal,BitVec.setWidth_eq,decide_false,Bool.not_false,Bool.not_true,if_false,if_true]
    simp [Quic.StreamDrop.ARM64.x,Quic.StreamDrop.ARM64.offset,execStp,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,Memory.writeSized,State.writeReg64,State.writeReg,State.readReg64,State.setMem,State.advancePC]
    repeat' split
    all_goals
      refine ⟨?_,?_⟩
      first
      | with_reducible apply Quic.StreamDrop.ARM64.MemoryFrame.refl
      | with_reducible apply pair
      | with_reducible apply word
      | with_reducible apply word32
      | skip
    all_goals try with_reducible rfl
    all_goals try rw [show s.sp + 18446744073709551568#64 = s.sp - 48 by bv_omega]
    all_goals exact ok _ _ List.mem_cons_self

set_option maxHeartbeats 490000 in
theorem receiveStable {p : Profile} {b : Buffers} (base : Address) (s : State)
    (i : Fin Quic.StreamDropRx.ARM64.words.length) (ok : LocalWrites p b (Quic.StreamDropRx.ARM64.observe base i.val s)) :
    Stable p b s ((Quic.StreamDropRx.ARM64.program base).evalInst
      (Quic.StreamDropRx.ARM64.instructions[i.val]'(by exact i.isLt)) s) := by
  by_cases pos : i.val ∈ [0, 4, 11, 12]
  case neg =>
    apply unchanged
    apply quiet
    have checked : (List.range 19).all (fun j => [0, 4, 11, 12].contains j ||
        noStore Quic.StreamDropRx.ARM64.instructions[j]!) = true := by decide +kernel
    have bound : i.val < 19 := i.isLt
    have hit := List.all_eq_true.mp checked _ (List.mem_range.mpr bound)
    have no : [0, 4, 11, 12].contains i.val = false := by simpa using pos
    simpa only [no,Bool.false_or,List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i.val < Quic.StreamDropRx.ARM64.instructions.length from i.isLt),
      Option.getD_some] using hit
  have word (a : Address) (v : Address) (fit : ∀ i < 8, Writable p b (a + BitVec.ofNat 64 i)) :
      Quic.StreamDrop.ARM64.MemoryFrame (Writable p b) s.mem (s.mem.write64 a v) :=
    Quic.StreamDrop.ARM64.MemoryFrame.word _ _ _ fit
  have word32 (a : Address) (v : BitVec 32) (fit : ∀ i < 4, Writable p b (a + BitVec.ofNat 64 i)) :
      Quic.StreamDrop.ARM64.MemoryFrame (Writable p b) s.mem (s.mem.write32 a v) :=
    Quic.StreamDrop.ARM64.MemoryFrame.word32 _ _ _ fit
  have pair (a x y : Address) (fit : ∀ i < 16, Writable p b (a + BitVec.ofNat 64 i)) :
      Quic.StreamDrop.ARM64.MemoryFrame (Writable p b) s.mem ((s.mem.write64 a x).write64 (a+8#64) y) := by
    apply (word a x (fun i hi => fit i (by omega))).trans
    apply Quic.StreamDrop.ARM64.MemoryFrame.word
    intro j hj
    rw [BitVec.add_assoc]
    have h := fit (8+j) (by omega)
    rw [BitVec.ofNat_add] at h
    exact h
  obtain ⟨i, hi⟩ := i
  simp only [List.mem_cons,List.not_mem_nil,or_false] at pos
  obtain rfl | rfl | rfl | rfl := pos
  all_goals
    simp only [Fin.val_mk,Quic.StreamDropRx.ARM64.instructions,List.getElem_cons_zero,
      List.getElem_cons_succ,Program.evalInst,execInstWithSvc,execStp,
      execStr,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,
      BitVec.add_zero,Memory.writeSized,State.setStatus,State.setMem,State.advancePC,
      State.readReg64,Bool.false_eq_true,extendVal,BitVec.setWidth_eq,decide_false,Bool.not_false,Bool.not_true,if_false,if_true]
    simp [Quic.StreamDropRx.ARM64.x,Quic.StreamDropRx.ARM64.offset,execStp,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,MemWidth.bytes,Memory.writeSized,State.writeReg64,State.writeReg,State.readReg64,State.setMem,State.advancePC]
    repeat' split
    all_goals
      refine ⟨?_,?_⟩
      first
      | with_reducible apply Quic.StreamDrop.ARM64.MemoryFrame.refl
      | with_reducible apply pair
      | with_reducible apply word
      | with_reducible apply word32
      | skip
    all_goals try with_reducible rfl
    all_goals try rw [show s.sp + 18446744073709551568#64 = s.sp - 48 by bv_omega]
    all_goals exact ok _ _ List.mem_cons_self

end Quic.OnStopSending.ARM64
