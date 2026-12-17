import Proofs.QuicStreamFreeRISCV64Stage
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

theorem stage_index (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 114)) :
    ∃ t, Runs a ((reverseLog (buffers a)).take 2) s t ∧
      Staged a m t 120 (BitVec.ofNat 64 a.input.layout.stream) := by
  have cell := inputCell_fit e
  have delta : ptr (buffers a) a.input.layout.stream - (buffers a).state =
      BitVec.ofNat 64 a.input.layout.stream := by
    rw [ptr,BitVec.add_comm,BitVec.add_sub_cancel]
  have p : At (a := a) load s 114 := c.atPC e pc
  have r0 := one_sub e p (by decide) (lhs := 18) (rhs := 25) (dst := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ c.stream c.state rfl
  dsimp only at r0
  rw [delta] at r0
  let u := regStep load.actualEntry 114 s 5 (BitVec.ofNat 64 a.input.layout.stream)
  have p1 : At (a := a) load u 118 := r0.2
  have sp1 : HasWord u 2 (frameBase (buffers a)) := c.sp.regKeep (by decide)
  have val : HasWord u 5 (BitVec.ofNat 64 a.input.layout.stream) := word_set (validReg _ (by decide)) _
  have grant : canWrite (buffers a) (inputCell (buffers a)) 8 :=
    ⟨.inr rfl,cell.aligned,.inr cell.write⟩
  obtain ⟨run,next⟩ := one_store8 e p1 (by decide)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _
    sp1 val 112 rfl rfl grant cell.aligned
  let t := storeStep load.actualEntry 118 u (a.physical (inputCell (buffers a))) 8
    ((BitVec.ofNat 64 a.input.layout.stream).setWidth (8 * 8))
  obtain ⟨frame,mem⟩ := store_at e (s := u) (c.frame.mem p1.frame rfl)
    next.frame grant (off := 118) (w := (BitVec.ofNat 64 a.input.layout.stream)) rfl
  obtain ⟨view,spill,input⟩ := c.stage_mem e (t := t) (v := (BitVec.ofNat 64 a.input.layout.stream)) mem
  have ctl : Control a m t :=
    ⟨frame,view,spill,sp1.storeKeep,(c.state.regKeep (by decide)).storeKeep,
      (c.stream.regKeep (by decide)).storeKeep,(c.conn.regKeep (by decide)).storeKeep⟩
  refine ⟨t,?_,ctl,by rw [e.entry]; exact next.pc,input⟩
  have path := r0.1.append run
  simp only [observe,e.width,reg2 sp1,List.cons_append,List.nil_append] at path
  unfold reverseLog
  rw [e.entry]
  exact path

theorem stage_slot (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 166)) (x : Candidate s i) (wanted : Wanted a s) :
    ∃ t, Runs a (((seekLog (buffers a)).drop 2).take 2) s t ∧
      Staged a m t 170 (BitVec.ofNat 64 i) ∧ Wanted a t := by
  have cell := inputCell_fit e
  have p : At (a := a) load s 166 := c.atPC e pc
  unfold Candidate at x
  unfold Wanted at wanted
  have r0 := one_add e p (by decide) (lhs := 0) (rhs := 5) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl x rfl
  dsimp only at r0
  rw [BitVec.zero_add] at r0
  let u := regStep load.actualEntry 166 s 10 (BitVec.ofNat 64 i)
  have p1 : At (a := a) load u 168 := r0.2
  have sp1 : HasWord u 2 (frameBase (buffers a)) := c.sp.regKeep (by decide)
  have val : HasWord u 10 (BitVec.ofNat 64 i) := word_set (validReg _ (by decide)) _
  have grant : canWrite (buffers a) (inputCell (buffers a)) 8 :=
    ⟨.inr rfl,cell.aligned,.inr cell.write⟩
  obtain ⟨run,next⟩ := one_store8 e p1 (by decide)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _
    sp1 val 112 rfl rfl grant cell.aligned
  let t := storeStep load.actualEntry 168 u (a.physical (inputCell (buffers a))) 8
    ((BitVec.ofNat 64 i).setWidth (8 * 8))
  obtain ⟨frame,mem⟩ := store_at e (s := u) (c.frame.mem p1.frame rfl)
    next.frame grant (off := 168) (w := (BitVec.ofNat 64 i)) rfl
  obtain ⟨view,spill,input⟩ := c.stage_mem e (t := t) (v := (BitVec.ofNat 64 i)) mem
  have ctl : Control a m t :=
    ⟨frame,view,spill,sp1.storeKeep,(c.state.regKeep (by decide)).storeKeep,
      (c.stream.regKeep (by decide)).storeKeep,(c.conn.regKeep (by decide)).storeKeep⟩
  refine ⟨t,?_,⟨ctl,by rw [e.entry]; exact next.pc,input⟩,(wanted.regKeep (by decide)).storeKeep⟩
  have path := r0.1.append run
  simp only [observe,e.width,reg2 sp1,List.cons_append,List.nil_append] at path
  unfold seekLog
  rw [e.entry]
  exact path

end Quic.StreamFree.RISCV64
