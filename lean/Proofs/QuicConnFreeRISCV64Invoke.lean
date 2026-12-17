import Proofs.QuicConnFreeRISCV64Call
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
variable {m : Bytes} {off i : Nat}
open Quic.StreamFree (shape)
open Quic.HeapAlloc (Heap)

theorem invoke_tls (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 38)) (arg : HasWord s 10 (BitVec.ofNat 64 off)) (small : off < 2^64) :
    ∃ t, Runs a ((tlsCall (buffers a) a.input.layout).drop 1) s t ∧
      Parked a t .tls off m ∧ t.regs.get? .x18 = s.regs.get? .x18 ∧ t.regs.get? .x19 = s.regs.get? .x19 ∧ t.regs.get? .x20 = s.regs.get? .x20 := by
  have cell := releaseCell_fit e
  have stack : canWrite (buffers a) (releaseCell (buffers a)) 8 :=
    ⟨.inr rfl,cell.aligned,.inr cell.write⟩
  have p0 : At (a := a) load s 38 := c.atPC e pc
  have run0 := one_store8 e p0 (by decide) (base := 2) (src := 10)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (releaseCell (buffers a)) c.sp arg 128 rfl rfl stack cell.aligned
  let u1 := storeStep load.actualEntry 38 s
    (a.physical (releaseCell (buffers a))) 8 ((BitVec.ofNat 64 off).setWidth (8*8))
  have p1 : At (a := a) load u1 40 := run0.2
  obtain ⟨f1,m1⟩ := store_at e c.frame (t := u1) p1.frame stack (off := 38) (w := BitVec.ofNat 64 off) rfl
  have sp1 : HasWord u1 2 (frameBase (buffers a)) := c.sp.storeKeep
  have state1 : HasWord u1 25 (buffers a).state := c.state.storeKeep
  have conn1 : HasWord u1 9 (ptr (buffers a) a.input.layout.conn) := c.conn.storeKeep
  let u2 := regStep load.actualEntry 40 u1 11 (releaseCell (buffers a))
  have run1 := one_addi e p1 (by decide) (src := 2) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp1 128 rfl
  have p2 : At (a := a) load u2 42 := run1.2
  have state2 : HasWord u2 25 (buffers a).state := state1.regKeep (by decide)
  have run2 := one_add e p2 (by decide) (lhs := 0) (rhs := 25) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0#64 _ (by rfl) state2 rfl
  dsimp only at run2
  rw [BitVec.zero_add] at run2
  let u3 := regStep load.actualEntry 42 u2 10 (buffers a).state
  have p3 : At (a := a) load u3 44 := run2.2
  have ctl : Control a m u3 :=
    ⟨f1.mem p3.frame rfl,by change View _ (bytes a u1) _; rw [m1]; exact c.view.stack e.geometry cell.read _,
      by change Spill _ _ (bytes a u1); rw [m1]; exact releaseCell_store e c.spill _,
      (sp1.regKeep (by decide)).regKeep (by decide),state2.regKeep (by decide),
      (conn1.regKeep (by decide)).regKeep (by decide)⟩
  have stored : readLE (bytes a u3) (releaseCell (buffers a)).toNat 8 = off := by
    change readLE (bytes a u1) _ _ = _
    rw [m1]; exact wordWritten_nat small
  have arg0 : HasWord u3 10 (buffers a).state := word_set (validReg _ (by decide)) _
  have arg1 : HasWord u2 11 (releaseCell (buffers a)) := word_set (validReg _ (by decide)) _
  obtain ⟨run3,done⟩ := park e ctl arg0 (arg1.regKeep (by decide)) stored
    (i := 44) (rx := .tls) (by rw [e.entry]; exact p3.pc) (by decide) rfl
    (-32476) rfl (tls_target e) rfl
  refine ⟨_,?_,done,?_,?_,?_⟩
  · have path := ((run0.1.append run1.1).append run2.1).append run3
    simp only [observe,e.width,reg2 c.sp,List.cons_append,List.nil_append] at path
    unfold tlsCall
    rw [e.entry]
    exact path
  all_goals simp only [callStep,stage,u3,regStep,u2,u1,storeStep,patch_regs,xreg]
  all_goals repeat rw [read_put_other _ _ _ _ (by decide)]
  all_goals rw [patch_regs,read_put_other _ _ _ _ (by decide)]

theorem invoke_history (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 82)) (arg : HasWord s 10 (BitVec.ofNat 64 off)) (small : off < 2^64) :
    ∃ t, Runs a ((historyCall (buffers a)).drop 0) s t ∧
      Parked a t .history off m ∧ t.regs.get? .x18 = s.regs.get? .x18 ∧ t.regs.get? .x19 = s.regs.get? .x19 ∧ t.regs.get? .x20 = s.regs.get? .x20 := by
  have cell := releaseCell_fit e
  have stack : canWrite (buffers a) (releaseCell (buffers a)) 8 :=
    ⟨.inr rfl,cell.aligned,.inr cell.write⟩
  have p0 : At (a := a) load s 82 := c.atPC e pc
  have run0 := one_store8 e p0 (by decide) (base := 2) (src := 10)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (releaseCell (buffers a)) c.sp arg 128 rfl rfl stack cell.aligned
  let u1 := storeStep load.actualEntry 82 s
    (a.physical (releaseCell (buffers a))) 8 ((BitVec.ofNat 64 off).setWidth (8*8))
  have p1 : At (a := a) load u1 84 := run0.2
  obtain ⟨f1,m1⟩ := store_at e c.frame (t := u1) p1.frame stack (off := 82) (w := BitVec.ofNat 64 off) rfl
  have sp1 : HasWord u1 2 (frameBase (buffers a)) := c.sp.storeKeep
  have state1 : HasWord u1 25 (buffers a).state := c.state.storeKeep
  have conn1 : HasWord u1 9 (ptr (buffers a) a.input.layout.conn) := c.conn.storeKeep
  let u2 := regStep load.actualEntry 84 u1 11 (releaseCell (buffers a))
  have run1 := one_addi e p1 (by decide) (src := 2) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp1 128 rfl
  have p2 : At (a := a) load u2 86 := run1.2
  have state2 : HasWord u2 25 (buffers a).state := state1.regKeep (by decide)
  have run2 := one_add e p2 (by decide) (lhs := 0) (rhs := 25) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0#64 _ (by rfl) state2 rfl
  dsimp only at run2
  rw [BitVec.zero_add] at run2
  let u3 := regStep load.actualEntry 86 u2 10 (buffers a).state
  have p3 : At (a := a) load u3 88 := run2.2
  have ctl : Control a m u3 :=
    ⟨f1.mem p3.frame rfl,by change View _ (bytes a u1) _; rw [m1]; exact c.view.stack e.geometry cell.read _,
      by change Spill _ _ (bytes a u1); rw [m1]; exact releaseCell_store e c.spill _,
      (sp1.regKeep (by decide)).regKeep (by decide),state2.regKeep (by decide),
      (conn1.regKeep (by decide)).regKeep (by decide)⟩
  have stored : readLE (bytes a u3) (releaseCell (buffers a)).toNat 8 = off := by
    change readLE (bytes a u1) _ _ = _
    rw [m1]; exact wordWritten_nat small
  have arg0 : HasWord u3 10 (buffers a).state := word_set (validReg _ (by decide)) _
  have arg1 : HasWord u2 11 (releaseCell (buffers a)) := word_set (validReg _ (by decide)) _
  obtain ⟨run3,done⟩ := park e ctl arg0 (arg1.regKeep (by decide)) stored
    (i := 88) (rx := .history) (by rw [e.entry]; exact p3.pc) (by decide) rfl
    (-32520) rfl (history_target e) rfl
  refine ⟨_,?_,done,?_,?_,?_⟩
  · have path := ((run0.1.append run1.1).append run2.1).append run3
    simp only [observe,e.width,reg2 c.sp,List.cons_append,List.nil_append] at path
    unfold historyCall
    rw [e.entry]
    exact path
  all_goals simp only [callStep,stage,u3,regStep,u2,u1,storeStep,patch_regs,xreg]
  all_goals repeat rw [read_put_other _ _ _ _ (by decide)]
  all_goals rw [patch_regs,read_put_other _ _ _ _ (by decide)]

theorem invoke_ring (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 94)) (arg : HasWord s 10 (BitVec.ofNat 64 off)) (small : off < 2^64) :
    ∃ t, Runs a ((ringCall (buffers a)).drop 1) s t ∧
      Parked a t .ring off m ∧ t.regs.get? .x18 = s.regs.get? .x18 ∧ t.regs.get? .x19 = s.regs.get? .x19 ∧ t.regs.get? .x20 = s.regs.get? .x20 := by
  have cell := releaseCell_fit e
  have stack : canWrite (buffers a) (releaseCell (buffers a)) 8 :=
    ⟨.inr rfl,cell.aligned,.inr cell.write⟩
  have p0 : At (a := a) load s 94 := c.atPC e pc
  have run0 := one_store8 e p0 (by decide) (base := 2) (src := 10)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (releaseCell (buffers a)) c.sp arg 128 rfl rfl stack cell.aligned
  let u1 := storeStep load.actualEntry 94 s
    (a.physical (releaseCell (buffers a))) 8 ((BitVec.ofNat 64 off).setWidth (8*8))
  have p1 : At (a := a) load u1 96 := run0.2
  obtain ⟨f1,m1⟩ := store_at e c.frame (t := u1) p1.frame stack (off := 94) (w := BitVec.ofNat 64 off) rfl
  have sp1 : HasWord u1 2 (frameBase (buffers a)) := c.sp.storeKeep
  have state1 : HasWord u1 25 (buffers a).state := c.state.storeKeep
  have conn1 : HasWord u1 9 (ptr (buffers a) a.input.layout.conn) := c.conn.storeKeep
  let u2 := regStep load.actualEntry 96 u1 11 (releaseCell (buffers a))
  have run1 := one_addi e p1 (by decide) (src := 2) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp1 128 rfl
  have p2 : At (a := a) load u2 98 := run1.2
  have state2 : HasWord u2 25 (buffers a).state := state1.regKeep (by decide)
  have run2 := one_add e p2 (by decide) (lhs := 0) (rhs := 25) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0#64 _ (by rfl) state2 rfl
  dsimp only at run2
  rw [BitVec.zero_add] at run2
  let u3 := regStep load.actualEntry 98 u2 10 (buffers a).state
  have p3 : At (a := a) load u3 100 := run2.2
  have ctl : Control a m u3 :=
    ⟨f1.mem p3.frame rfl,by change View _ (bytes a u1) _; rw [m1]; exact c.view.stack e.geometry cell.read _,
      by change Spill _ _ (bytes a u1); rw [m1]; exact releaseCell_store e c.spill _,
      (sp1.regKeep (by decide)).regKeep (by decide),state2.regKeep (by decide),
      (conn1.regKeep (by decide)).regKeep (by decide)⟩
  have stored : readLE (bytes a u3) (releaseCell (buffers a)).toNat 8 = off := by
    change readLE (bytes a u1) _ _ = _
    rw [m1]; exact wordWritten_nat small
  have arg0 : HasWord u3 10 (buffers a).state := word_set (validReg _ (by decide)) _
  have arg1 : HasWord u2 11 (releaseCell (buffers a)) := word_set (validReg _ (by decide)) _
  obtain ⟨run3,done⟩ := park e ctl arg0 (arg1.regKeep (by decide)) stored
    (i := 100) (rx := .ring) (by rw [e.entry]; exact p3.pc) (by decide) rfl
    (-32532) rfl (ring_target e) rfl
  refine ⟨_,?_,done,?_,?_,?_⟩
  · have path := ((run0.1.append run1.1).append run2.1).append run3
    simp only [observe,e.width,reg2 c.sp,List.cons_append,List.nil_append] at path
    unfold ringCall
    rw [e.entry]
    exact path
  all_goals simp only [callStep,stage,u3,regStep,u2,u1,storeStep,patch_regs,xreg]
  all_goals repeat rw [read_put_other _ _ _ _ (by decide)]
  all_goals rw [patch_regs,read_put_other _ _ _ _ (by decide)]

theorem invoke_token (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 108)) (arg : HasWord s 10 (BitVec.ofNat 64 off)) (small : off < 2^64) :
    ∃ t, Runs a ((tokenCall (buffers a) a.input.layout).drop 1) s t ∧
      Parked a t .token off m ∧ t.regs.get? .x18 = s.regs.get? .x18 ∧ t.regs.get? .x19 = s.regs.get? .x19 ∧ t.regs.get? .x20 = s.regs.get? .x20 := by
  have cell := releaseCell_fit e
  have stack : canWrite (buffers a) (releaseCell (buffers a)) 8 :=
    ⟨.inr rfl,cell.aligned,.inr cell.write⟩
  have p0 : At (a := a) load s 108 := c.atPC e pc
  have run0 := one_store8 e p0 (by decide) (base := 2) (src := 10)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (releaseCell (buffers a)) c.sp arg 128 rfl rfl stack cell.aligned
  let u1 := storeStep load.actualEntry 108 s
    (a.physical (releaseCell (buffers a))) 8 ((BitVec.ofNat 64 off).setWidth (8*8))
  have p1 : At (a := a) load u1 110 := run0.2
  obtain ⟨f1,m1⟩ := store_at e c.frame (t := u1) p1.frame stack (off := 108) (w := BitVec.ofNat 64 off) rfl
  have sp1 : HasWord u1 2 (frameBase (buffers a)) := c.sp.storeKeep
  have state1 : HasWord u1 25 (buffers a).state := c.state.storeKeep
  have conn1 : HasWord u1 9 (ptr (buffers a) a.input.layout.conn) := c.conn.storeKeep
  let u2 := regStep load.actualEntry 110 u1 11 (releaseCell (buffers a))
  have run1 := one_addi e p1 (by decide) (src := 2) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp1 128 rfl
  have p2 : At (a := a) load u2 112 := run1.2
  have state2 : HasWord u2 25 (buffers a).state := state1.regKeep (by decide)
  have run2 := one_add e p2 (by decide) (lhs := 0) (rhs := 25) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0#64 _ (by rfl) state2 rfl
  dsimp only at run2
  rw [BitVec.zero_add] at run2
  let u3 := regStep load.actualEntry 112 u2 10 (buffers a).state
  have p3 : At (a := a) load u3 114 := run2.2
  have ctl : Control a m u3 :=
    ⟨f1.mem p3.frame rfl,by change View _ (bytes a u1) _; rw [m1]; exact c.view.stack e.geometry cell.read _,
      by change Spill _ _ (bytes a u1); rw [m1]; exact releaseCell_store e c.spill _,
      (sp1.regKeep (by decide)).regKeep (by decide),state2.regKeep (by decide),
      (conn1.regKeep (by decide)).regKeep (by decide)⟩
  have stored : readLE (bytes a u3) (releaseCell (buffers a)).toNat 8 = off := by
    change readLE (bytes a u1) _ _ = _
    rw [m1]; exact wordWritten_nat small
  have arg0 : HasWord u3 10 (buffers a).state := word_set (validReg _ (by decide)) _
  have arg1 : HasWord u2 11 (releaseCell (buffers a)) := word_set (validReg _ (by decide)) _
  obtain ⟨run3,done⟩ := park e ctl arg0 (arg1.regKeep (by decide)) stored
    (i := 114) (rx := .token) (by rw [e.entry]; exact p3.pc) (by decide) rfl
    (-32546) rfl (token_target e) rfl
  refine ⟨_,?_,done,?_,?_,?_⟩
  · have path := ((run0.1.append run1.1).append run2.1).append run3
    simp only [observe,e.width,reg2 c.sp,List.cons_append,List.nil_append] at path
    unfold tokenCall
    rw [e.entry]
    exact path
  all_goals simp only [callStep,stage,u3,regStep,u2,u1,storeStep,patch_regs,xreg]
  all_goals repeat rw [read_put_other _ _ _ _ (by decide)]
  all_goals rw [patch_regs,read_put_other _ _ _ _ (by decide)]

theorem invoke_tx (e : Loaded load a) (c : Control a m s) (i : Nat)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 128)) (arg : HasWord s 10 (BitVec.ofNat 64 off)) (small : off < 2^64) :
    ∃ t, Runs a ((txCall (buffers a) a.input.layout i).drop 1) s t ∧
      Parked a t .tx off m ∧ t.regs.get? .x18 = s.regs.get? .x18 ∧ t.regs.get? .x19 = s.regs.get? .x19 ∧ t.regs.get? .x20 = s.regs.get? .x20 := by
  have cell := releaseCell_fit e
  have stack : canWrite (buffers a) (releaseCell (buffers a)) 8 :=
    ⟨.inr rfl,cell.aligned,.inr cell.write⟩
  have p0 : At (a := a) load s 128 := c.atPC e pc
  have run0 := one_store8 e p0 (by decide) (base := 2) (src := 10)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (releaseCell (buffers a)) c.sp arg 128 rfl rfl stack cell.aligned
  let u1 := storeStep load.actualEntry 128 s
    (a.physical (releaseCell (buffers a))) 8 ((BitVec.ofNat 64 off).setWidth (8*8))
  have p1 : At (a := a) load u1 130 := run0.2
  obtain ⟨f1,m1⟩ := store_at e c.frame (t := u1) p1.frame stack (off := 128) (w := BitVec.ofNat 64 off) rfl
  have sp1 : HasWord u1 2 (frameBase (buffers a)) := c.sp.storeKeep
  have state1 : HasWord u1 25 (buffers a).state := c.state.storeKeep
  have conn1 : HasWord u1 9 (ptr (buffers a) a.input.layout.conn) := c.conn.storeKeep
  let u2 := regStep load.actualEntry 130 u1 11 (releaseCell (buffers a))
  have run1 := one_addi e p1 (by decide) (src := 2) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp1 128 rfl
  have p2 : At (a := a) load u2 132 := run1.2
  have state2 : HasWord u2 25 (buffers a).state := state1.regKeep (by decide)
  have run2 := one_add e p2 (by decide) (lhs := 0) (rhs := 25) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0#64 _ (by rfl) state2 rfl
  dsimp only at run2
  rw [BitVec.zero_add] at run2
  let u3 := regStep load.actualEntry 132 u2 10 (buffers a).state
  have p3 : At (a := a) load u3 134 := run2.2
  have ctl : Control a m u3 :=
    ⟨f1.mem p3.frame rfl,by change View _ (bytes a u1) _; rw [m1]; exact c.view.stack e.geometry cell.read _,
      by change Spill _ _ (bytes a u1); rw [m1]; exact releaseCell_store e c.spill _,
      (sp1.regKeep (by decide)).regKeep (by decide),state2.regKeep (by decide),
      (conn1.regKeep (by decide)).regKeep (by decide)⟩
  have stored : readLE (bytes a u3) (releaseCell (buffers a)).toNat 8 = off := by
    change readLE (bytes a u1) _ _ = _
    rw [m1]; exact wordWritten_nat small
  have arg0 : HasWord u3 10 (buffers a).state := word_set (validReg _ (by decide)) _
  have arg1 : HasWord u2 11 (releaseCell (buffers a)) := word_set (validReg _ (by decide)) _
  obtain ⟨run3,done⟩ := park e ctl arg0 (arg1.regKeep (by decide)) stored
    (i := 134) (rx := .tx) (by rw [e.entry]; exact p3.pc) (by decide) rfl
    (-32566) rfl (tx_target e) rfl
  refine ⟨_,?_,done,?_,?_,?_⟩
  · have path := ((run0.1.append run1.1).append run2.1).append run3
    simp only [observe,e.width,reg2 c.sp,List.cons_append,List.nil_append] at path
    unfold txCall
    rw [e.entry]
    exact path
  all_goals simp only [callStep,stage,u3,regStep,u2,u1,storeStep,patch_regs,xreg]
  all_goals repeat rw [read_put_other _ _ _ _ (by decide)]
  all_goals rw [patch_regs,read_put_other _ _ _ _ (by decide)]

theorem invoke_rx (e : Loaded load a) (c : Control a m s) (i : Nat)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 142)) (arg : HasWord s 10 (BitVec.ofNat 64 off)) (small : off < 2^64) :
    ∃ t, Runs a ((rxCall (buffers a) a.input.layout i).drop 1) s t ∧
      Parked a t .rx off m ∧ t.regs.get? .x18 = s.regs.get? .x18 ∧ t.regs.get? .x19 = s.regs.get? .x19 ∧ t.regs.get? .x20 = s.regs.get? .x20 := by
  have cell := releaseCell_fit e
  have stack : canWrite (buffers a) (releaseCell (buffers a)) 8 :=
    ⟨.inr rfl,cell.aligned,.inr cell.write⟩
  have p0 : At (a := a) load s 142 := c.atPC e pc
  have run0 := one_store8 e p0 (by decide) (base := 2) (src := 10)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (releaseCell (buffers a)) c.sp arg 128 rfl rfl stack cell.aligned
  let u1 := storeStep load.actualEntry 142 s
    (a.physical (releaseCell (buffers a))) 8 ((BitVec.ofNat 64 off).setWidth (8*8))
  have p1 : At (a := a) load u1 144 := run0.2
  obtain ⟨f1,m1⟩ := store_at e c.frame (t := u1) p1.frame stack (off := 142) (w := BitVec.ofNat 64 off) rfl
  have sp1 : HasWord u1 2 (frameBase (buffers a)) := c.sp.storeKeep
  have state1 : HasWord u1 25 (buffers a).state := c.state.storeKeep
  have conn1 : HasWord u1 9 (ptr (buffers a) a.input.layout.conn) := c.conn.storeKeep
  let u2 := regStep load.actualEntry 144 u1 11 (releaseCell (buffers a))
  have run1 := one_addi e p1 (by decide) (src := 2) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp1 128 rfl
  have p2 : At (a := a) load u2 146 := run1.2
  have state2 : HasWord u2 25 (buffers a).state := state1.regKeep (by decide)
  have run2 := one_add e p2 (by decide) (lhs := 0) (rhs := 25) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0#64 _ (by rfl) state2 rfl
  dsimp only at run2
  rw [BitVec.zero_add] at run2
  let u3 := regStep load.actualEntry 146 u2 10 (buffers a).state
  have p3 : At (a := a) load u3 148 := run2.2
  have ctl : Control a m u3 :=
    ⟨f1.mem p3.frame rfl,by change View _ (bytes a u1) _; rw [m1]; exact c.view.stack e.geometry cell.read _,
      by change Spill _ _ (bytes a u1); rw [m1]; exact releaseCell_store e c.spill _,
      (sp1.regKeep (by decide)).regKeep (by decide),state2.regKeep (by decide),
      (conn1.regKeep (by decide)).regKeep (by decide)⟩
  have stored : readLE (bytes a u3) (releaseCell (buffers a)).toNat 8 = off := by
    change readLE (bytes a u1) _ _ = _
    rw [m1]; exact wordWritten_nat small
  have arg0 : HasWord u3 10 (buffers a).state := word_set (validReg _ (by decide)) _
  have arg1 : HasWord u2 11 (releaseCell (buffers a)) := word_set (validReg _ (by decide)) _
  obtain ⟨run3,done⟩ := park e ctl arg0 (arg1.regKeep (by decide)) stored
    (i := 148) (rx := .rx) (by rw [e.entry]; exact p3.pc) (by decide) rfl
    (-32580) rfl (rx_target e) rfl
  refine ⟨_,?_,done,?_,?_,?_⟩
  · have path := ((run0.1.append run1.1).append run2.1).append run3
    simp only [observe,e.width,reg2 c.sp,List.cons_append,List.nil_append] at path
    unfold rxCall
    rw [e.entry]
    exact path
  all_goals simp only [callStep,stage,u3,regStep,u2,u1,storeStep,patch_regs,xreg]
  all_goals repeat rw [read_put_other _ _ _ _ (by decide)]
  all_goals rw [patch_regs,read_put_other _ _ _ _ (by decide)]

end Quic.ConnFree.RISCV64
