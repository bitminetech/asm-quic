import Proofs.QuicStreamFreeRISCV64Staged
import Expected.QuicStreamFreeRISCV64
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicStreamFreeRISCV64Fetch

noncomputable section
namespace Quic.StreamFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFree.Registered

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
  conn : HasWord s 19 (ptr (buffers a) a.input.layout.conn)
  input : wordAt (bytes a s) (inputCell (buffers a)) = v

variable {base ret result : Address}

theorem TableCall.ready (e : Loaded load a) (c : TableCall a s m base ret v)
    (d : Directory a.input.layout m a.input.heap.start) :
    LookupReady a s base ret (ptr (buffers a) 928) (inputCell (buffers a))
      (BitVec.ofNat 64 a.input.layout.table) v := by
  have fit : StreamAt.metadataOffset + 8 ≤ (buffers a).extent := by
    have high : 944 ≤ (buffers a).extent := a.input.room.metadata
    unfold StreamAt.metadataOffset
    omega
  have table := c.read e fit
  rw [d.header.streamTable] at table
  refine ⟨c.frame,c.pc,c.link,c.stack,c.state,c.table,c.arg,c.out,table,?_⟩
  exact (mappedWord (a := a) (s := s) (inputCell_fit e).fit rfl).trans c.input

theorem TableCall.back (e : Loaded load a) (c : TableCall a s m base ret v)
    (post : Looked a s t ret result) :
    Control a m t ∧ t.regs.get? .PC = some ret ∧
      mappedBytes (mapping a t) (outputCell (buffers a)) 8 = result ∧
      (Wanted a s → Wanted a t) := by
  have h := c.resume e c.stack post
  refine ⟨⟨h.frame,h.view,h.spill,h.sp,h.state,h.stream,?_⟩,h.pc,h.result,?_⟩
  · exact (post.kept .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans c.conn
  · intro x
    exact (post.kept .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans x

theorem index_site (e : Loaded load a) :
    a.calls.index.actualCall = (buffers a).entry + BitVec.ofNat 64 128 := by
  rw [e.link.indexPC e.incoming.1]
  have eq : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [eq]
  rfl

theorem index_setup (e : Loaded load a) (h : Staged a m s 120 v) :
    ∃ t, Runs a ((reverseLog (buffers a)).drop 2) s t ∧
      TableCall a t m a.calls.index.actualEntry (a.calls.index.actualCall + 4) v ∧
      (Wanted a s → Wanted a t) := by
  let c := h.control
  have p0 : At (a := a) load s 120 := c.atPC e h.pc
  have r0 := one_addi e p0 (by decide) (src := 25) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ c.state 928 rfl
  let u1 := regStep load.actualEntry 120 s 10 (ptr (buffers a) 928)
  have p1 : At (a := a) load u1 124 := r0.2
  have arg0 : HasWord u1 10 (ptr (buffers a) 928) := word_set (validReg _ (by decide)) _
  have sp1 : HasWord u1 2 (frameBase (buffers a)) := c.sp.regKeep (by decide)
  have r1 := one_addi e p1 (by decide) (src := 2) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp1 112 rfl
  let u2 := regStep load.actualEntry 124 u1 11 (inputCell (buffers a))
  have p2 : At (a := a) load u2 126 := r1.2
  have arg1 : HasWord u2 11 (inputCell (buffers a)) := word_set (validReg _ (by decide)) _
  have sp2 : HasWord u2 2 (frameBase (buffers a)) := sp1.regKeep (by decide)
  have r2 := one_addi e p2 (by decide) (src := 2) (dst := 12)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp2 120 rfl
  let u3 := regStep load.actualEntry 126 u2 12 (outputCell (buffers a))
  have p3 : At (a := a) load u3 128 := r2.2
  have arg2 : HasWord u3 12 (outputCell (buffers a)) := word_set (validReg _ (by decide)) _
  have sp3 : HasWord u3 2 (frameBase (buffers a)) := sp2.regKeep (by decide)
  obtain ⟨r3,pc,frame,link⟩ := one_call e p3 (by decide) rfl (-37744) rfl _ (index_target e) e.indexAligned
  let t := callStep load.actualEntry 128 (buffers a).indexEntry u3
  have held : Held a m t :=
    ⟨c.frame.mem frame rfl,c.view,c.spill,(((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
      (((c.stream.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)⟩
  refine ⟨t,?_,⟨held,pc,?_,sp3.callKeep (by decide),
    ((arg0.regKeep (by decide)).regKeep (by decide)).callKeep (by decide),(arg1.regKeep (by decide)).callKeep (by decide),
    arg2.callKeep (by decide),(((c.conn.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),h.arg⟩,?_⟩
  · have run := ((r0.1.append r1.1).append r2.1).append r3
    simp only [observe,e.width,List.cons_append,List.nil_append] at run
    unfold reverseLog
    rw [e.entry]
    exact run
  · rw [index_site e,BitVec.add_assoc]
    exact link
  · unfold Wanted
    intro w
    exact (((w.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)

theorem slot_site (e : Loaded load a) :
    a.calls.slot.actualCall = (buffers a).entry + BitVec.ofNat 64 178 := by
  rw [e.link.slotPC e.incoming.1]
  have eq : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [eq]
  rfl

theorem slot_setup (e : Loaded load a) (h : Staged a m s 170 v) :
    ∃ t, Runs a ((seekLog (buffers a)).drop 4) s t ∧
      TableCall a t m a.calls.slot.actualEntry (a.calls.slot.actualCall + 4) v ∧
      (Wanted a s → Wanted a t) := by
  let c := h.control
  have p0 : At (a := a) load s 170 := c.atPC e h.pc
  have r0 := one_addi e p0 (by decide) (src := 25) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ c.state 928 rfl
  let u1 := regStep load.actualEntry 170 s 10 (ptr (buffers a) 928)
  have p1 : At (a := a) load u1 174 := r0.2
  have arg0 : HasWord u1 10 (ptr (buffers a) 928) := word_set (validReg _ (by decide)) _
  have sp1 : HasWord u1 2 (frameBase (buffers a)) := c.sp.regKeep (by decide)
  have r1 := one_addi e p1 (by decide) (src := 2) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp1 112 rfl
  let u2 := regStep load.actualEntry 174 u1 11 (inputCell (buffers a))
  have p2 : At (a := a) load u2 176 := r1.2
  have arg1 : HasWord u2 11 (inputCell (buffers a)) := word_set (validReg _ (by decide)) _
  have sp2 : HasWord u2 2 (frameBase (buffers a)) := sp1.regKeep (by decide)
  have r2 := one_addi e p2 (by decide) (src := 2) (dst := 12)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp2 120 rfl
  let u3 := regStep load.actualEntry 176 u2 12 (outputCell (buffers a))
  have p3 : At (a := a) load u3 178 := r2.2
  have arg2 : HasWord u3 12 (outputCell (buffers a)) := word_set (validReg _ (by decide)) _
  have sp3 : HasWord u3 2 (frameBase (buffers a)) := sp2.regKeep (by decide)
  obtain ⟨r3,pc,frame,link⟩ := one_call e p3 (by decide) rfl (-37826) rfl _ (slot_target e) e.slotAligned
  let t := callStep load.actualEntry 178 (buffers a).slotEntry u3
  have held : Held a m t :=
    ⟨c.frame.mem frame rfl,c.view,c.spill,(((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
      (((c.stream.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)⟩
  refine ⟨t,?_,⟨held,pc,?_,sp3.callKeep (by decide),
    ((arg0.regKeep (by decide)).regKeep (by decide)).callKeep (by decide),(arg1.regKeep (by decide)).callKeep (by decide),
    arg2.callKeep (by decide),(((c.conn.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),h.arg⟩,?_⟩
  · have run := ((r0.1.append r1.1).append r2.1).append r3
    simp only [observe,e.width,List.cons_append,List.nil_append] at run
    unfold seekLog
    rw [e.entry]
    exact run
  · rw [slot_site e,BitVec.add_assoc]
    exact link
  · unfold Wanted
    intro w
    exact (((w.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)

end Quic.StreamFree.RISCV64
