import Proofs.QuicStreamFreeRISCV64Call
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

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 8000000

variable {m : Bytes} {off n : Nat}

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem reg5 {v : Address} (h : HasWord s 5 v) : reg s .x5 = v := by
  change s.regs.get? .x5 = some v at h
  simp [reg,h]

theorem reg2 {v : Address} (h : HasWord s 2 v) : reg s .x2 = v := by
  change s.regs.get? .x2 = some v at h
  simp [reg,h]

theorem send_detach (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 60)) (arg : HasWord s 10 (BitVec.ofNat 64 off))
    (fit : off + 8 ≤ (buffers a).extent) (align : off % 8 = 0)
    (link : readLE m off 8 = n) :
    ∃ t, Runs a (sendRelease (buffers a) a.input.layout off) s t ∧
      Parked a t false off ((Write.mk (a.input.layout.stream + 72) 8 n).apply m) := by
  have bound : a.input.layout.stream + 72 + 8 ≤ (buffers a).extent := by
    have b : a.input.layout.stream + 352 ≤ (buffers a).extent := a.input.room.stream
    omega
  have small : off < 2^64 := by
    have r : (buffers a).state.toNat + (buffers a).extent ≤ 2^64 := e.geometry.stateValid
    omega
  have next : n < 2^64 := by rw [← link]; exact Quic.StreamDropRx.readLE_bound _ _ _
  have cell := releaseCell_fit e
  have ready : At (a := a) load s 60 := c.atPC e pc
  have loc : (a.input.layout.stream + 72) % 8 = 0 := by
    have := (Layout_align a.input.layout).1
    omega
  have field : canWrite (buffers a) (ptr (buffers a) (a.input.layout.stream + 72)) 8 :=
    ⟨.inr rfl,e.geometry.stateAligned bound loc,.inl (e.geometry.state bound (by decide))⟩
  have stack : canWrite (buffers a) (releaseCell (buffers a)) 8 :=
    ⟨.inr rfl,cell.aligned,.inr cell.write⟩
  let u1 := regStep load.actualEntry 60 s 5 (ptr (buffers a) off)
  have run0 := one_add e ready (by decide) (lhs := 25) (rhs := 10) (dst := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ _ c.state arg rfl
  have p1 : At (a := a) load u1 64 := run0.2
  have ptr1 : HasWord u1 5 (ptr (buffers a) off) := word_set (validReg _ (by decide)) _
  have run1 := one_load8 e p1 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr1 0 rfl (ptr (buffers a) off)
    (BitVec.add_zero _) ⟨.inr rfl,e.geometry.stateAligned fit align,.inl (e.geometry.state fit (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have read1 : mappedBytes (mapping a u1) (ptr (buffers a) off) 8 = BitVec.ofNat 64 n := by
    rw [← link]
    exact c.read e fit
  dsimp only at run1
  rw [read1] at run1
  let u2 := regStep load.actualEntry 64 u1 5 (BitVec.ofNat 64 n)
  have p2 : At (a := a) load u2 68 := run1.2
  have target : HasWord u2 18 (ptr (buffers a) a.input.layout.stream) :=
    (c.stream.regKeep (by decide)).regKeep (by decide)
  have val : HasWord u2 5 (BitVec.ofNat 64 n) := word_set (validReg _ (by decide)) _
  have run2 := one_store8 e p2 (by decide) (base := 18) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ target val 72 rfl
    (ptr_add _ _ 72) field field.2.1
  let u3 := storeStep load.actualEntry 68 u2
    (a.physical (ptr (buffers a) (a.input.layout.stream + 72))) 8 ((BitVec.ofNat 64 n).setWidth (8*8))
  have p3 : At (a := a) load u3 72 := run2.2
  have f2 : Framed a u2 := c.frame.mem p2.frame rfl
  obtain ⟨f3,m3⟩ := store_at e f2 (t := u3) p3.frame field (off := 68) (w := BitVec.ofNat 64 n) rfl
  have sp : HasWord u3 2 (frameBase (buffers a)) :=
    ((c.sp.regKeep (by decide)).regKeep (by decide)).storeKeep
  have index : HasWord u3 10 (BitVec.ofNat 64 off) :=
    ((arg.regKeep (by decide)).regKeep (by decide)).storeKeep
  have run3 := one_store8 e p3 (by decide) (base := 2) (src := 10)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (releaseCell (buffers a)) sp index 128 rfl rfl stack cell.aligned
  let u4 := storeStep load.actualEntry 72 u3
    (a.physical (releaseCell (buffers a))) 8 ((BitVec.ofNat 64 off).setWidth (8*8))
  have p4 : At (a := a) load u4 74 := run3.2
  obtain ⟨f4,m4⟩ := store_at e f3 (t := u4) p4.frame stack (off := 72) (w := BitVec.ofNat 64 off) rfl
  rw [m3] at m4
  obtain ⟨view,spill,stored⟩ := c.released e (t := u4) bound next small m4
  have sp4 : HasWord u4 2 (frameBase (buffers a)) := sp.storeKeep
  have state4 : HasWord u4 25 (buffers a).state :=
    ((c.state.regKeep (by decide)).regKeep (by decide)).storeKeep.storeKeep
  have conn4 : HasWord u4 19 (ptr (buffers a) a.input.layout.conn) :=
    ((c.conn.regKeep (by decide)).regKeep (by decide)).storeKeep.storeKeep
  let u5 := regStep load.actualEntry 74 u4 11 (releaseCell (buffers a))
  have run4 := one_addi e p4 (by decide) (src := 2) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp4 128 rfl
  have p5 : At (a := a) load u5 76 := run4.2
  have state5 : HasWord u5 25 (buffers a).state := state4.regKeep (by decide)
  have run5 := one_add e p5 (by decide) (lhs := 0) (rhs := 25) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0#64 _ (by rfl) state5 rfl
  dsimp only at run5
  rw [BitVec.zero_add] at run5
  let u6 := regStep load.actualEntry 76 u5 10 (buffers a).state
  have p6 : At (a := a) load u6 78 := run5.2
  have stream4 : HasWord u4 18 (ptr (buffers a) a.input.layout.stream) := target.storeKeep.storeKeep
  have ctl : Control a ((Write.mk (a.input.layout.stream + 72) 8 n).apply m) u6 :=
    ⟨f4.mem p6.frame rfl,view,spill,(sp4.regKeep (by decide)).regKeep (by decide),
      state5.regKeep (by decide),(stream4.regKeep (by decide)).regKeep (by decide),
      (conn4.regKeep (by decide)).regKeep (by decide)⟩
  have arg0 : HasWord u6 10 (buffers a).state := word_set (validReg _ (by decide)) _
  have arg1 : HasWord u5 11 (releaseCell (buffers a)) := word_set (validReg _ (by decide)) _
  obtain ⟨run6,done⟩ := park e ctl arg0 (arg1.regKeep (by decide)) stored
    (i := 78) (rx := false) (by rw [e.entry]; exact p6.pc) (by decide) rfl
    (-39086) rfl (send_target e) rfl
  refine ⟨_,?_,done⟩
  have path := (((((run0.1.append run1.1).append run2.1).append run3.1).append run4.1).append
    run5.1).append run6
  have log : sendRelease (buffers a) a.input.layout off =
      [observe (address load.actualEntry 60) 60 s,
       observe (address load.actualEntry 64) 64 u1,
       observe (address load.actualEntry 68) 68 u2,
       observe (address load.actualEntry 72) 72 u3,
       observe (address load.actualEntry 74) 74 u4,
       observe (address load.actualEntry 76) 76 u5,
       observe (address load.actualEntry 78) 78 u6] := by
    simp only [sendRelease,observe,e.width,e.entry,reg5 ptr1,reg18 target,reg2 sp]
    rfl
  rw [log]
  exact path

theorem receive_detach (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 90)) (arg : HasWord s 10 (BitVec.ofNat 64 off))
    (fit : off + 8 ≤ (buffers a).extent) (align : off % 8 = 0)
    (link : readLE m off 8 = n) :
    ∃ t, Runs a (receiveRelease (buffers a) a.input.layout off) s t ∧
      Parked a t true off ((Write.mk (a.input.layout.stream + 304) 8 n).apply m) := by
  have bound : a.input.layout.stream + 304 + 8 ≤ (buffers a).extent := by
    have b : a.input.layout.stream + 352 ≤ (buffers a).extent := a.input.room.stream
    omega
  have small : off < 2^64 := by
    have r : (buffers a).state.toNat + (buffers a).extent ≤ 2^64 := e.geometry.stateValid
    omega
  have next : n < 2^64 := by rw [← link]; exact Quic.StreamDropRx.readLE_bound _ _ _
  have cell := releaseCell_fit e
  have ready : At (a := a) load s 90 := c.atPC e pc
  have loc : (a.input.layout.stream + 304) % 8 = 0 := by
    have := (Layout_align a.input.layout).1
    omega
  have field : canWrite (buffers a) (ptr (buffers a) (a.input.layout.stream + 304)) 8 :=
    ⟨.inr rfl,e.geometry.stateAligned bound loc,.inl (e.geometry.state bound (by decide))⟩
  have stack : canWrite (buffers a) (releaseCell (buffers a)) 8 :=
    ⟨.inr rfl,cell.aligned,.inr cell.write⟩
  let u1 := regStep load.actualEntry 90 s 5 (ptr (buffers a) off)
  have run0 := one_add e ready (by decide) (lhs := 25) (rhs := 10) (dst := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ _ c.state arg rfl
  have p1 : At (a := a) load u1 94 := run0.2
  have ptr1 : HasWord u1 5 (ptr (buffers a) off) := word_set (validReg _ (by decide)) _
  have run1 := one_load8 e p1 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr1 0 rfl (ptr (buffers a) off)
    (BitVec.add_zero _) ⟨.inr rfl,e.geometry.stateAligned fit align,.inl (e.geometry.state fit (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have read1 : mappedBytes (mapping a u1) (ptr (buffers a) off) 8 = BitVec.ofNat 64 n := by
    rw [← link]
    exact c.read e fit
  dsimp only at run1
  rw [read1] at run1
  let u2 := regStep load.actualEntry 94 u1 5 (BitVec.ofNat 64 n)
  have p2 : At (a := a) load u2 98 := run1.2
  have target : HasWord u2 18 (ptr (buffers a) a.input.layout.stream) :=
    (c.stream.regKeep (by decide)).regKeep (by decide)
  have val : HasWord u2 5 (BitVec.ofNat 64 n) := word_set (validReg _ (by decide)) _
  have run2 := one_store8 e p2 (by decide) (base := 18) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ target val 304 rfl
    (ptr_add _ _ 304) field field.2.1
  let u3 := storeStep load.actualEntry 98 u2
    (a.physical (ptr (buffers a) (a.input.layout.stream + 304))) 8 ((BitVec.ofNat 64 n).setWidth (8*8))
  have p3 : At (a := a) load u3 102 := run2.2
  have f2 : Framed a u2 := c.frame.mem p2.frame rfl
  obtain ⟨f3,m3⟩ := store_at e f2 (t := u3) p3.frame field (off := 98) (w := BitVec.ofNat 64 n) rfl
  have sp : HasWord u3 2 (frameBase (buffers a)) :=
    ((c.sp.regKeep (by decide)).regKeep (by decide)).storeKeep
  have index : HasWord u3 10 (BitVec.ofNat 64 off) :=
    ((arg.regKeep (by decide)).regKeep (by decide)).storeKeep
  have run3 := one_store8 e p3 (by decide) (base := 2) (src := 10)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (releaseCell (buffers a)) sp index 128 rfl rfl stack cell.aligned
  let u4 := storeStep load.actualEntry 102 u3
    (a.physical (releaseCell (buffers a))) 8 ((BitVec.ofNat 64 off).setWidth (8*8))
  have p4 : At (a := a) load u4 104 := run3.2
  obtain ⟨f4,m4⟩ := store_at e f3 (t := u4) p4.frame stack (off := 102) (w := BitVec.ofNat 64 off) rfl
  rw [m3] at m4
  obtain ⟨view,spill,stored⟩ := c.released e (t := u4) bound next small m4
  have sp4 : HasWord u4 2 (frameBase (buffers a)) := sp.storeKeep
  have state4 : HasWord u4 25 (buffers a).state :=
    ((c.state.regKeep (by decide)).regKeep (by decide)).storeKeep.storeKeep
  have conn4 : HasWord u4 19 (ptr (buffers a) a.input.layout.conn) :=
    ((c.conn.regKeep (by decide)).regKeep (by decide)).storeKeep.storeKeep
  let u5 := regStep load.actualEntry 104 u4 11 (releaseCell (buffers a))
  have run4 := one_addi e p4 (by decide) (src := 2) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp4 128 rfl
  have p5 : At (a := a) load u5 106 := run4.2
  have state5 : HasWord u5 25 (buffers a).state := state4.regKeep (by decide)
  have run5 := one_add e p5 (by decide) (lhs := 0) (rhs := 25) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0#64 _ (by rfl) state5 rfl
  dsimp only at run5
  rw [BitVec.zero_add] at run5
  let u6 := regStep load.actualEntry 106 u5 10 (buffers a).state
  have p6 : At (a := a) load u6 108 := run5.2
  have stream4 : HasWord u4 18 (ptr (buffers a) a.input.layout.stream) := target.storeKeep.storeKeep
  have ctl : Control a ((Write.mk (a.input.layout.stream + 304) 8 n).apply m) u6 :=
    ⟨f4.mem p6.frame rfl,view,spill,(sp4.regKeep (by decide)).regKeep (by decide),
      state5.regKeep (by decide),(stream4.regKeep (by decide)).regKeep (by decide),
      (conn4.regKeep (by decide)).regKeep (by decide)⟩
  have arg0 : HasWord u6 10 (buffers a).state := word_set (validReg _ (by decide)) _
  have arg1 : HasWord u5 11 (releaseCell (buffers a)) := word_set (validReg _ (by decide)) _
  obtain ⟨run6,done⟩ := park e ctl arg0 (arg1.regKeep (by decide)) stored
    (i := 108) (rx := true) (by rw [e.entry]; exact p6.pc) (by decide) rfl
    (-39116) rfl (receive_target e) rfl
  refine ⟨_,?_,done⟩
  have path := (((((run0.1.append run1.1).append run2.1).append run3.1).append run4.1).append
    run5.1).append run6
  have log : receiveRelease (buffers a) a.input.layout off =
      [observe (address load.actualEntry 90) 90 s,
       observe (address load.actualEntry 94) 94 u1,
       observe (address load.actualEntry 98) 98 u2,
       observe (address load.actualEntry 102) 102 u3,
       observe (address load.actualEntry 104) 104 u4,
       observe (address load.actualEntry 106) 106 u5,
       observe (address load.actualEntry 108) 108 u6] := by
    simp only [receiveRelease,observe,e.width,e.entry,reg5 ptr1,reg18 target,reg2 sp]
    rfl
  rw [log]
  exact path

end Quic.StreamFree.RISCV64
