import Proofs.QuicConnFreeRISCV64Stage
import Expected.QuicConnFreeRISCV64Complete
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicConnFreeRISCV64Fetch

noncomputable section
namespace Quic.ConnFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}
variable {m : Bytes} {i j : Nat} {v : Address}

structure TableCall (a : Invocation) (s : RAMMachine) (m : Bytes) (base ret v : Address) : Prop extends Held a m s where
  pc : s.regs.get? .PC = some base
  link : s.regs.get? .x1 = some ret
  stack : HasWord s 2 (frameBase (buffers a))
  table : HasWord s 10 (ptr (buffers a) 928)
  arg : HasWord s 11 (inputCell (buffers a))
  out : HasWord s 12 (outputCell (buffers a))
  input : wordAt (bytes a s) (inputCell (buffers a)) = v

variable {base ret result : Address}

theorem TableCall.ready (e : Loaded load a) (c : TableCall a s m base ret v)
    (d : readLE m StreamAt.metadataOffset 8 = a.input.layout.base.table) :
    LookupReady a s base ret (ptr (buffers a) 928) (inputCell (buffers a))
      (BitVec.ofNat 64 a.input.layout.base.table) v := by
  have fit : StreamAt.metadataOffset + 8 ≤ (buffers a).extent := by
    have high : 944 ≤ (buffers a).extent := a.input.room.metadata
    unfold StreamAt.metadataOffset
    omega
  have table := c.read e fit
  rw [d] at table
  refine ⟨c.frame,c.pc,c.link,c.stack,c.state,c.table,c.arg,c.out,table,?_⟩
  exact (mappedWord (a := a) (s := s) (inputCell_fit e).fit rfl).trans c.input

theorem slot_site (e : Loaded load a) :
    a.calls.slot.actualCall = (buffers a).entry + BitVec.ofNat 64 194 := by
  rw [e.link.slotPC e.incoming.1]
  have eq : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [eq]
  rfl

theorem slot_setup (e : Loaded load a) (h : Staged a m s 186 v) :
    LoopRegs a s → ∃ t, Runs a ((slotCall (buffers a)).drop 1) s t ∧
      TableCall a t m a.calls.slot.actualEntry (a.calls.slot.actualCall + 4) v ∧ LoopRegs a t := by
  intro regs
  have ring : HasWord s 20 (BitVec.ofNat 64 a.input.fields.ring) := regs.2
  let c := h.control
  have p0 : At (a := a) load s 186 := c.atPC e h.pc
  have r0 := one_addi e p0 (by decide) (src := 25) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ c.state 928 rfl
  let u1 := regStep load.actualEntry 186 s 10 (ptr (buffers a) 928)
  have p1 : At (a := a) load u1 190 := r0.2
  have arg0 : HasWord u1 10 (ptr (buffers a) 928) := word_set (validReg _ (by decide)) _
  have sp1 : HasWord u1 2 (frameBase (buffers a)) := c.sp.regKeep (by decide)
  have r1 := one_addi e p1 (by decide) (src := 2) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp1 112 rfl
  let u2 := regStep load.actualEntry 190 u1 11 (inputCell (buffers a))
  have p2 : At (a := a) load u2 192 := r1.2
  have arg1 : HasWord u2 11 (inputCell (buffers a)) := word_set (validReg _ (by decide)) _
  have sp2 : HasWord u2 2 (frameBase (buffers a)) := sp1.regKeep (by decide)
  have r2 := one_addi e p2 (by decide) (src := 2) (dst := 12)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp2 120 rfl
  let u3 := regStep load.actualEntry 192 u2 12 (outputCell (buffers a))
  have p3 : At (a := a) load u3 194 := r2.2
  have arg2 : HasWord u3 12 (outputCell (buffers a)) := word_set (validReg _ (by decide)) _
  have sp3 : HasWord u3 2 (frameBase (buffers a)) := sp2.regKeep (by decide)
  obtain ⟨r3,pc,frame,link⟩ := one_call e p3 (by decide) rfl (-31266) rfl _ (slot_target e) e.slotAligned
  let t := callStep load.actualEntry 194 (buffers a).slotEntry u3
  have held : Held a m t :=
    ⟨c.frame.mem frame rfl,c.view,c.spill,(((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
      (((c.conn.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)⟩
  refine ⟨t,?_,⟨held,pc,?_,sp3.callKeep (by decide),
    ((arg0.regKeep (by decide)).regKeep (by decide)).callKeep (by decide),(arg1.regKeep (by decide)).callKeep (by decide),
    arg2.callKeep (by decide),h.arg⟩,
    (((regs.1.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
    (((ring.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)⟩
  · have run := ((r0.1.append r1.1).append r2.1).append r3
    simp only [observe,e.width,List.cons_append,List.nil_append] at run
    unfold slotCall
    rw [e.entry]
    exact run
  · rw [slot_site e,BitVec.add_assoc]
    exact link

theorem get_slot (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 184))
    (d : readLE m StreamAt.metadataOffset 8 = a.input.layout.base.table)
    (valid : i < a.input.layout.streams) (x : HasWord s 18 (BitVec.ofNat 64 i)) :
    LoopRegs a s → ∃ t, Runs a (slotCall (buffers a) ++ slotLog (buffers a)) s t ∧
      Control a m t ∧ t.regs.get? .PC = some (address (buffers a).entry 198) ∧
      mappedBytes (mapping a t) (outputCell (buffers a)) 8 = BitVec.ofNat 64 (a.input.layout.base.slot i) ∧ LoopRegs a t := by
  intro regs
  obtain ⟨y,r1,staged,r4⟩ := stage_slot e c pc x regs
  obtain ⟨z,r2,call,r5⟩ := slot_setup e staged r4
  obtain ⟨t,r3,ok⟩ := slot_run e valid (call.ready e d)
  have h := call.resume e call.stack ok
  have ret := h.pc
  rw [slot_site e,BitVec.add_assoc] at ret
  have path := r1.append r2
  rw [List.take_append_drop] at path
  exact ⟨t,path.append r3,⟨h.frame,h.view,h.spill,h.sp,h.state,h.conn⟩,ret,h.result,
    (ok.kept .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r5.1,
    (ok.kept .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r5.2⟩

end Quic.ConnFree.RISCV64
