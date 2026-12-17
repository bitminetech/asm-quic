import Proofs.QuicStreamFreeRISCV64Connect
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

theorem get_conn (e : Loaded load a) (c : AtConn a s) :
    ∃ t, Runs a (connLog (buffers a) a.input.layout) s t ∧
      Resumed a (original a) t ((buffers a).entry + BitVec.ofNat 64 48)
        (BitVec.ofNat 64 a.input.layout.conn) := by
  have tableFit : ConnAt.metadataOffset + 8 ≤ (buffers a).extent := by
    have room : 944 ≤ (buffers a).extent := a.input.room.metadata
    unfold ConnAt.metadataOffset
    omega
  have fit : a.input.layout.stream + 8 + 8 ≤ (buffers a).extent := by
    have room : a.input.layout.stream + 352 ≤ (buffers a).extent := a.input.room.stream
    omega
  have dir : Directory a.input.layout (original a) a.input.heap.start := a.input.input.directory
  have table := c.read e tableFit
  rw [dir.header.connTable] at table
  have arg : readLE (original a) (a.input.layout.stream+8) 8 = a.input.layout.owner :=
    (Links.locate dir.links).2.2.2.1
  have owner := c.read e fit
  rw [arg] at owner
  obtain ⟨t,run,post⟩ := conn_run e (s := s)
    ⟨c.frame,c.pc,c.link,c.stack,c.state,c.table,c.owner,c.out,table,owner⟩
  have resumed := c.resume e c.stack post
  rw [conn_site e,BitVec.add_assoc] at resumed
  exact ⟨t,run,resumed⟩

theorem begin_loop (e : Loaded load a)
    (c : Resumed a (original a) s ((buffers a).entry + BitVec.ofNat 64 48)
      (BitVec.ofNat 64 a.input.layout.conn)) :
    ∃ t, Runs a (enteredLog (buffers a)) s t ∧ Control a (original a) t ∧
      t.regs.get? .PC = some (position (buffers a) (.loop false)) := by
  have p : At (a := a) load s 48 := ⟨by rw [← e.entry]; exact c.pc,c.frame.1⟩
  have cell := outputCell_fit e
  have r0 := one_load8 e p (by decide) (src := 2) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c.sp 120 rfl
    (outputCell (buffers a)) rfl ⟨.inr rfl,cell.aligned,.inr (.inr cell.read)⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r0
  rw [c.result] at r0
  let u := regStep load.actualEntry 48 s 10 (BitVec.ofNat 64 a.input.layout.conn)
  have p1 : At (a := a) load u 50 := r0.2
  have a0 : HasWord u 10 (BitVec.ofNat 64 a.input.layout.conn) := word_set (validReg _ (by decide)) _
  have st : HasWord u 25 (buffers a).state := c.state.regKeep (by decide)
  have r1 := one_add e p1 (by decide) (lhs := 10) (rhs := 25) (dst := 10)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ a0 st rfl
  dsimp only at r1
  rw [BitVec.add_comm (BitVec.ofNat 64 a.input.layout.conn)] at r1
  let v := regStep load.actualEntry 50 u 10 (ptr (buffers a) a.input.layout.conn)
  have p2 : At (a := a) load v 52 := r1.2
  have addr : HasWord v 10 (ptr (buffers a) a.input.layout.conn) := word_set (validReg _ (by decide)) _
  have r2 := one_add e p2 (by decide) (lhs := 0) (rhs := 10) (dst := 19)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall]) 0#64 _ rfl addr rfl
  dsimp only at r2
  rw [BitVec.zero_add] at r2
  let t := regStep load.actualEntry 52 v 19 (ptr (buffers a) a.input.layout.conn)
  have p3 : At (a := a) load t 54 := r2.2
  refine ⟨t,?_,⟨c.frame.mem p3.frame rfl,c.view,c.spill,
    ((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    (st.regKeep (by decide)).regKeep (by decide),
    ((c.stream.regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    word_set (validReg _ (by decide)) _⟩,?_⟩
  · have run := (r0.1.append r1.1).append r2.1
    simp only [observe,e.width,reg2 c.sp,List.cons_append,List.nil_append] at run
    unfold enteredLog
    rw [e.entry]
    exact run
  · unfold position
    rw [e.entry]
    exact p3.pc

theorem enter_loop (e : Loaded load a) :
    ∃ t, Runs a (trace (publicKey a.input) .enter) a.initial t ∧
      Control a (original a) t ∧ t.regs.get? .PC = some (position (buffers a) (.loop false)) := by
  obtain ⟨u,r0,h0⟩ := push_all e
  obtain ⟨v,r1,h1⟩ := connect e h0
  obtain ⟨w,r2,h2⟩ := get_conn e h1
  obtain ⟨t,r3,control,pc⟩ := begin_loop e h2
  have init := r0.append r1
  rw [List.take_append_drop] at init
  exact ⟨t,(init.append r2).append r3,control,pc⟩

end Quic.StreamFree.RISCV64
