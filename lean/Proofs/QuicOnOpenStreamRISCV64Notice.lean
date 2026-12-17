import Proofs.QuicOnOpenStreamRISCV64Success
import Proofs.QuicOnOpenStreamNotify

noncomputable section
namespace Quic.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

set_option maxHeartbeats 640000

def noticeLog (p : Buffers) : List Event :=
  [⟨p.entry + 92, 4, []⟩,
   ⟨p.entry + 94, 4, []⟩,
   ⟨p.entry + 98, 2, [(.write,localAt p 128,8)]⟩,
   ⟨p.entry + 100, 4, [(.write,localAt p 136,8)]⟩,
   ⟨p.entry + 102, 2, []⟩,
   ⟨p.entry + 104, 4, []⟩,
   ⟨p.entry + 106, 2, []⟩]

theorem notice_scope (e : Loaded load a) : Scoped .linuxRV a.b (noticeLog a.b) := by
  have size : (a.b.code .linuxRV).size = 160 := by rfl
  obtain ⟨cell1,pos1⟩ := temp_position e (d := 128) (by decide) (by decide)
  obtain ⟨cell2,pos2⟩ := temp_position e (d := 136) (by decide) (by decide)
  refine Scoped.cons (e.geometry.observed (d := 92) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 94) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 98) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr cell1.write))) ?_
  refine Scoped.cons (e.geometry.observed (d := 100) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr cell2.write))) ?_
  refine Scoped.cons (e.geometry.observed (d := 102) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 104) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 106) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem stage_notice (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 92)) :
    ∃ t, Runs a (noticeLog a.b) s t ∧ Control a (original a) t ∧ Notice .linuxRV a.b (bytes a t) ∧
      t.regs.get? .PC = some (address (buffers a).entry 108) ∧ HasWord t 10 (a.b.actions) ∧
      HasWord t 11 (a.b.appendArg .linuxRV) ∧
      HasWord t 12 (a.b.output .linuxRV) := by
  obtain ⟨cell1,pos1⟩ := temp_position e (d := 128) (by decide) (by decide)
  obtain ⟨cell2,pos2⟩ := temp_position e (d := 136) (by decide) (by decide)
  have p38 := c.atPC e (off := 92) pc
  have r38 := one_addi e p38 (by decide) (src := 0) (dst := 10)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,StreamNew.RISCV64.volatileReg,ScratchRegister]) 0 rfl 6 rfl
  let u39 := regStep load.actualEntry 92 s 10 6
  have p39 : At (a := a) load u39 94 := r38.2
  have v1 : HasWord u39 10 6 := word_set (validReg _ (by decide)) _
  have r39 := one_addi e p39 (by decide) (src := 0) (dst := 11)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,StreamNew.RISCV64.volatileReg,ScratchRegister]) 0 rfl 40 rfl
  let u40 := regStep load.actualEntry 94 u39 11 40
  have p40 : At (a := a) load u40 98 := r39.2
  have v2 : HasWord u40 11 40 := word_set (validReg _ (by decide)) _
  have sp1 : HasWord u40 2 (frameBase a.b) := ((c.sp.regKeep (by decide)).regKeep (by decide))
  have ok1 : canWrite a.b (localAt a.b 128) 8 :=
    ⟨.inr rfl,cell1.aligned,.inr (.inr cell1.write)⟩
  have r40 := one_store8 e p40 (by decide) (base := 2) (src := 10)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ sp1 (v1.regKeep (by decide)) 128 rfl rfl ok1 cell1.aligned
  let u41 := storeStep load.actualEntry 98 u40 (a.physical (localAt a.b 128)) 8 6
  have p41 : At (a := a) load u41 100 := r40.2
  obtain ⟨f1,m1⟩ := store_at e (c.frame.mem p40.frame rfl) p41.frame ok1 (t := u41)
    (w := 6) (off := 98) rfl
  obtain ⟨view1,spill1⟩ := temp_store e c (t := u41) (d := 128)
    (w := 6) (by decide) (by decide) (by decide) m1
  have c1 : Control a (original a) u41 :=
    ⟨f1,view1,spill1,sp1.storeKeep,
      ((c.state.regKeep (by decide)).regKeep (by decide)).storeKeep,((c.actions.regKeep (by decide)).regKeep (by decide)).storeKeep,((c.event.regKeep (by decide)).regKeep (by decide)).storeKeep⟩
  have sp2 : HasWord u41 2 (frameBase a.b) := sp1.storeKeep
  have ok2 : canWrite a.b (localAt a.b 136) 8 :=
    ⟨.inr rfl,cell2.aligned,.inr (.inr cell2.write)⟩
  have r41 := one_store8 e p41 (by decide) (base := 2) (src := 11)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ sp2 v2.storeKeep 136 rfl rfl ok2 cell2.aligned
  let u42 := storeStep load.actualEntry 100 u41 (a.physical (localAt a.b 136)) 8 40
  have p42 : At (a := a) load u42 102 := r41.2
  obtain ⟨f2,m2⟩ := store_at e f1 p42.frame ok2 (t := u42)
    (w := 40) (off := 100) rfl
  obtain ⟨view2,spill2⟩ := temp_store e c1 (t := u42) (d := 136)
    (w := 40) (by decide) (by decide) (by decide) m2
  have c2 : Control a (original a) u42 :=
    ⟨f2,view2,spill2,sp2.storeKeep,
      c1.state.storeKeep,c1.actions.storeKeep,c1.event.storeKeep⟩
  have r42 := one_add e p42 (by decide) (lhs := 0) (rhs := 19) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,StreamNew.RISCV64.volatileReg,ScratchRegister]) 0#64 _ rfl c2.actions rfl
  dsimp only at r42
  rw [BitVec.zero_add] at r42
  let u43 := regStep load.actualEntry 102 u42 10 a.b.actions
  have p43 : At (a := a) load u43 104 := r42.2
  have act : HasWord u43 10 a.b.actions := word_set (validReg _ (by decide)) _
  have r43 := one_addi e p43 (by decide) (src := 2) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,StreamNew.RISCV64.volatileReg,ScratchRegister]) _ (c2.sp.regKeep (by decide)) 128 rfl
  let u44 := regStep load.actualEntry 104 u43 11 (a.b.appendArg .linuxRV)
  have p44 : At (a := a) load u44 106 := r43.2
  have arg : HasWord u44 11 (a.b.appendArg .linuxRV) := word_set (validReg _ (by decide)) _
  have r44 := one_addi e p44 (by decide) (src := 2) (dst := 12)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,StreamNew.RISCV64.volatileReg,ScratchRegister]) _ ((c2.sp.regKeep (by decide)).regKeep (by decide)) 144 rfl
  let u45 := regStep load.actualEntry 106 u44 12 (a.b.output .linuxRV)
  have out : a.b.output .linuxRV = frameBase a.b + 144 := by
    unfold Buffers.output Buffers.appendArg;rw [BitVec.add_assoc];rfl
  have p45 : At (a := a) load u45 108 := by unfold u45;rw [out];exact r44.2
  refine ⟨u45,?_,⟨f2.mem p45.frame rfl,view2,spill2,
    (((c2.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),(((c2.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),(((c2.actions.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),(((c2.event.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))⟩,?_,
    by rw [e.entry];exact p45.pc,((act.regKeep (by decide)).regKeep (by decide)),arg.regKeep (by decide),word_set (validReg _ (by decide)) _⟩
  · have run := ((((((r38.1.append r39.1).append r40.1).append r41.1).append r42.1).append r43.1).append r44.1)
    simp only [observe,e.width,List.cons_append,List.nil_append,reg2 sp1,reg2 sp2] at run
    rw [noticeLog,e.entry]
    unfold u45
    rw [out]
    exact run
  · have writtenPair := m2.trans (congrArg (fun b => written b (localAt a.b 136) 40) m1)
    exact notice (u := localAt a.b 128) (v := localAt a.b 136) (b := a.b) (p := .linuxRV) rfl (by change frameBase a.b + 136 = frameBase a.b + 128 + 8;rw [BitVec.add_assoc];rfl)
      (by omega) writtenPair

end Quic.OnOpenStream.RISCV64
