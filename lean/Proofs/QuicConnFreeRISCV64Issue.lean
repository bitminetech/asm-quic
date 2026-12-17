import Proofs.QuicConnFreeRISCV64Invoke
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

theorem reg9 {v : Address} (h : HasWord s 9 v) : reg s .x9 = v := by
  change s.regs.get? .x9 = some v at h
  simp [reg,h]

theorem reg19 {v : Address} (h : HasWord s 19 v) : reg s .x19 = v := by
  change s.regs.get? .x19 = some v at h
  simp [reg,h]

theorem reg20 {v : Address} (h : HasWord s 20 v) : reg s .x20 = v := by
  change s.regs.get? .x20 = some v at h
  simp [reg,h]

theorem reg31 {v : Address} (h : HasWord s 31 v) : reg s .x31 = v := by
  change s.regs.get? .x31 = some v at h
  simp [reg,h]

theorem reg6 {v : Address} (h : HasWord s 6 v) : reg s .x6 = v := by
  change s.regs.get? .x6 = some v at h
  simp [reg,h]

theorem reg5 {v : Address} (h : HasWord s 5 v) : reg s .x5 = v := by
  change s.regs.get? .x5 = some v at h
  simp [reg,h]

theorem reg11 {v : Address} (h : HasWord s 11 v) : reg s .x11 = v := by
  change s.regs.get? .x11 = some v at h
  simp [reg,h]

theorem issue_tls (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (position (buffers a) (.tls)))
    (read : readLE m (a.input.layout.conn + 2032) 8 = off) :
    ∃ t, Runs a (tlsCall (buffers a) a.input.layout) s t ∧ Parked a t .tls off m ∧ t.regs.get? .x18 = s.regs.get? .x18 ∧ t.regs.get? .x19 = s.regs.get? .x19 ∧ t.regs.get? .x20 = s.regs.get? .x20 := by
  have p0 := c.atPC e (off := 34) pc
  have fit : a.input.layout.conn + 2032 + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.conn + 2520 ≤ (buffers a).extent := a.input.room.connection
    omega
  have small : off < 2^64 := by rw [← read]; exact Quic.StreamDropRx.readLE_bound _ _ _
  have align : (a.input.layout.conn + 2032) % 8 = 0 := by

    have := Layout_align a.input.layout
    omega
  have r0 := one_load8 e p0 (by decide) (src := 9) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c.conn 2032 rfl
    (ptr (buffers a) (a.input.layout.conn + 2032)) (ptr_add _ _ 2032)
    ⟨.inr rfl,e.geometry.stateAligned fit align,.inl (e.geometry.state fit (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r0
  rw [c.read e fit,read] at r0
  let u1 := regStep load.actualEntry 34 s 10 (BitVec.ofNat 64 off)
  have p1 : At (a := a) load u1 38 := r0.2
  have loaded : HasWord u1 10 (BitVec.ofNat 64 off) := word_set (validReg _ (by decide)) _
  have ctl : Control a m u1 := c.transport p1.frame rfl (c.sp.regKeep (by decide))
    (c.state.regKeep (by decide)) (c.conn.regKeep (by decide))
  obtain ⟨t,tail,ready,r,saved,ring⟩ := invoke_tls e ctl (by rw [e.entry]; exact p1.pc) loaded small
  have keep18 : u1.regs.get? .x18 = s.regs.get? .x18 := by
    unfold u1 regStep stage
    repeat rw [read_put_other _ _ _ _ (by decide)]
  have keep19 : u1.regs.get? .x19 = s.regs.get? .x19 := by
    unfold u1 regStep stage
    repeat rw [read_put_other _ _ _ _ (by decide)]
  have keep20 : u1.regs.get? .x20 = s.regs.get? .x20 := by
    unfold u1 regStep stage
    repeat rw [read_put_other _ _ _ _ (by decide)]
  refine ⟨t,?_,ready,r.trans keep18,saved.trans keep19,ring.trans keep20⟩
  have run := r0.1.append tail
  have first : (tlsCall (buffers a) a.input.layout).take 1 = [observe (address load.actualEntry 34) 34 s] := by
    simp only [tlsCall,observe,e.width,e.entry,reg9 c.conn]
    rfl
  rw [← first,List.take_append_drop] at run
  exact run

theorem issue_history (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (position (buffers a) (.history)))
    (arg : HasWord s 10 (BitVec.ofNat 64 off)) (small : off < 2^64) :
    ∃ t, Runs a (historyCall (buffers a)) s t ∧ Parked a t .history off m ∧ t.regs.get? .x18 = s.regs.get? .x18 ∧ t.regs.get? .x19 = s.regs.get? .x19 ∧ t.regs.get? .x20 = s.regs.get? .x20 := by
  exact invoke_history e c pc arg small

theorem issue_ring (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (position (buffers a) (.ring)))
    (arg : HasWord s 20 (BitVec.ofNat 64 off)) (small : off < 2^64) :
    ∃ t, Runs a (ringCall (buffers a)) s t ∧ Parked a t .ring off m ∧ t.regs.get? .x18 = s.regs.get? .x18 ∧ t.regs.get? .x19 = s.regs.get? .x19 ∧ t.regs.get? .x20 = s.regs.get? .x20 := by
  have p0 := c.atPC e (off := 92) pc
  have r0 := one_add e p0 (by decide) (lhs := 0) (rhs := 20) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl arg rfl
  dsimp only at r0
  rw [BitVec.zero_add] at r0
  let u1 := regStep load.actualEntry 92 s 10 (BitVec.ofNat 64 off)
  have p1 : At (a := a) load u1 94 := r0.2
  have loaded : HasWord u1 10 (BitVec.ofNat 64 off) := word_set (validReg _ (by decide)) _
  have ctl : Control a m u1 := c.transport p1.frame rfl (c.sp.regKeep (by decide))
    (c.state.regKeep (by decide)) (c.conn.regKeep (by decide))
  obtain ⟨t,tail,ready,r,saved,ring⟩ := invoke_ring e ctl (by rw [e.entry]; exact p1.pc) loaded small
  have keep18 : u1.regs.get? .x18 = s.regs.get? .x18 := by
    unfold u1 regStep stage
    repeat rw [read_put_other _ _ _ _ (by decide)]
  have keep19 : u1.regs.get? .x19 = s.regs.get? .x19 := by
    unfold u1 regStep stage
    repeat rw [read_put_other _ _ _ _ (by decide)]
  have keep20 : u1.regs.get? .x20 = s.regs.get? .x20 := by
    unfold u1 regStep stage
    repeat rw [read_put_other _ _ _ _ (by decide)]
  refine ⟨t,?_,ready,r.trans keep18,saved.trans keep19,ring.trans keep20⟩
  have run := r0.1.append tail
  have first : (ringCall (buffers a)).take 1 = [observe (address load.actualEntry 92) 92 s] := by
    simp only [ringCall,observe,e.width,e.entry]
    rfl
  rw [← first,List.take_append_drop] at run
  exact run

theorem issue_token (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (position (buffers a) (.token)))
    (read : readLE m (a.input.layout.conn + 328) 8 = off) :
    ∃ t, Runs a (tokenCall (buffers a) a.input.layout) s t ∧ Parked a t .token off m ∧ t.regs.get? .x18 = s.regs.get? .x18 ∧ t.regs.get? .x19 = s.regs.get? .x19 ∧ t.regs.get? .x20 = s.regs.get? .x20 := by
  have p0 := c.atPC e (off := 104) pc
  have fit : a.input.layout.conn + 328 + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.conn + 2520 ≤ (buffers a).extent := a.input.room.connection
    omega
  have small : off < 2^64 := by rw [← read]; exact Quic.StreamDropRx.readLE_bound _ _ _
  have align : (a.input.layout.conn + 328) % 8 = 0 := by

    have := Layout_align a.input.layout
    omega
  have r0 := one_load8 e p0 (by decide) (src := 9) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c.conn 328 rfl
    (ptr (buffers a) (a.input.layout.conn + 328)) (ptr_add _ _ 328)
    ⟨.inr rfl,e.geometry.stateAligned fit align,.inl (e.geometry.state fit (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r0
  rw [c.read e fit,read] at r0
  let u1 := regStep load.actualEntry 104 s 10 (BitVec.ofNat 64 off)
  have p1 : At (a := a) load u1 108 := r0.2
  have loaded : HasWord u1 10 (BitVec.ofNat 64 off) := word_set (validReg _ (by decide)) _
  have ctl : Control a m u1 := c.transport p1.frame rfl (c.sp.regKeep (by decide))
    (c.state.regKeep (by decide)) (c.conn.regKeep (by decide))
  obtain ⟨t,tail,ready,r,saved,ring⟩ := invoke_token e ctl (by rw [e.entry]; exact p1.pc) loaded small
  have keep18 : u1.regs.get? .x18 = s.regs.get? .x18 := by
    unfold u1 regStep stage
    repeat rw [read_put_other _ _ _ _ (by decide)]
  have keep19 : u1.regs.get? .x19 = s.regs.get? .x19 := by
    unfold u1 regStep stage
    repeat rw [read_put_other _ _ _ _ (by decide)]
  have keep20 : u1.regs.get? .x20 = s.regs.get? .x20 := by
    unfold u1 regStep stage
    repeat rw [read_put_other _ _ _ _ (by decide)]
  refine ⟨t,?_,ready,r.trans keep18,saved.trans keep19,ring.trans keep20⟩
  have run := r0.1.append tail
  have first : (tokenCall (buffers a) a.input.layout).take 1 = [observe (address load.actualEntry 104) 104 s] := by
    simp only [tokenCall,observe,e.width,e.entry,reg9 c.conn]
    rfl
  rw [← first,List.take_append_drop] at run
  exact run

theorem issue_tx (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (position (buffers a) (.tx i)))
    (ok : i < 3) (field : HasWord s 18 (ptr (buffers a) (a.input.layout.space i)))
    (read : readLE m ((a.input.layout.space i) + 368) 8 = off) :
    ∃ t, Runs a (txCall (buffers a) a.input.layout i) s t ∧ Parked a t .tx off m ∧ t.regs.get? .x18 = s.regs.get? .x18 ∧ t.regs.get? .x19 = s.regs.get? .x19 ∧ t.regs.get? .x20 = s.regs.get? .x20 := by
  have p0 := c.atPC e (off := 124) pc
  have fit : (a.input.layout.space i) + 368 + 8 ≤ (buffers a).extent := by
    have bound : (a.input.layout.space i) + 496 ≤ (buffers a).extent := a.input.room.space i ok
    omega
  have small : off < 2^64 := by rw [← read]; exact Quic.StreamDropRx.readLE_bound _ _ _
  have align : ((a.input.layout.space i) + 368) % 8 = 0 := by
    unfold Layout.space
    have := Layout_align a.input.layout
    omega
  have r0 := one_load8 e p0 (by decide) (src := 18) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ field 368 rfl
    (ptr (buffers a) ((a.input.layout.space i) + 368)) (ptr_add _ _ 368)
    ⟨.inr rfl,e.geometry.stateAligned fit align,.inl (e.geometry.state fit (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r0
  rw [c.read e fit,read] at r0
  let u1 := regStep load.actualEntry 124 s 10 (BitVec.ofNat 64 off)
  have p1 : At (a := a) load u1 128 := r0.2
  have loaded : HasWord u1 10 (BitVec.ofNat 64 off) := word_set (validReg _ (by decide)) _
  have ctl : Control a m u1 := c.transport p1.frame rfl (c.sp.regKeep (by decide))
    (c.state.regKeep (by decide)) (c.conn.regKeep (by decide))
  obtain ⟨t,tail,ready,r,saved,ring⟩ := invoke_tx e ctl i (by rw [e.entry]; exact p1.pc) loaded small
  have keep18 : u1.regs.get? .x18 = s.regs.get? .x18 := by
    unfold u1 regStep stage
    repeat rw [read_put_other _ _ _ _ (by decide)]
  have keep19 : u1.regs.get? .x19 = s.regs.get? .x19 := by
    unfold u1 regStep stage
    repeat rw [read_put_other _ _ _ _ (by decide)]
  have keep20 : u1.regs.get? .x20 = s.regs.get? .x20 := by
    unfold u1 regStep stage
    repeat rw [read_put_other _ _ _ _ (by decide)]
  refine ⟨t,?_,ready,r.trans keep18,saved.trans keep19,ring.trans keep20⟩
  have run := r0.1.append tail
  have first : (txCall (buffers a) a.input.layout i).take 1 = [observe (address load.actualEntry 124) 124 s] := by
    simp only [txCall,observe,e.width,e.entry,reg18 field]
    rfl
  rw [← first,List.take_append_drop] at run
  exact run

theorem issue_rx (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (position (buffers a) (.rx i)))
    (ok : i < 3) (field : HasWord s 18 (ptr (buffers a) (a.input.layout.space i)))
    (read : readLE m ((a.input.layout.space i) + 392) 8 = off) :
    ∃ t, Runs a (rxCall (buffers a) a.input.layout i) s t ∧ Parked a t .rx off m ∧ t.regs.get? .x18 = s.regs.get? .x18 ∧ t.regs.get? .x19 = s.regs.get? .x19 ∧ t.regs.get? .x20 = s.regs.get? .x20 := by
  have p0 := c.atPC e (off := 138) pc
  have fit : (a.input.layout.space i) + 392 + 8 ≤ (buffers a).extent := by
    have bound : (a.input.layout.space i) + 496 ≤ (buffers a).extent := a.input.room.space i ok
    omega
  have small : off < 2^64 := by rw [← read]; exact Quic.StreamDropRx.readLE_bound _ _ _
  have align : ((a.input.layout.space i) + 392) % 8 = 0 := by
    unfold Layout.space
    have := Layout_align a.input.layout
    omega
  have r0 := one_load8 e p0 (by decide) (src := 18) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ field 392 rfl
    (ptr (buffers a) ((a.input.layout.space i) + 392)) (ptr_add _ _ 392)
    ⟨.inr rfl,e.geometry.stateAligned fit align,.inl (e.geometry.state fit (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r0
  rw [c.read e fit,read] at r0
  let u1 := regStep load.actualEntry 138 s 10 (BitVec.ofNat 64 off)
  have p1 : At (a := a) load u1 142 := r0.2
  have loaded : HasWord u1 10 (BitVec.ofNat 64 off) := word_set (validReg _ (by decide)) _
  have ctl : Control a m u1 := c.transport p1.frame rfl (c.sp.regKeep (by decide))
    (c.state.regKeep (by decide)) (c.conn.regKeep (by decide))
  obtain ⟨t,tail,ready,r,saved,ring⟩ := invoke_rx e ctl i (by rw [e.entry]; exact p1.pc) loaded small
  have keep18 : u1.regs.get? .x18 = s.regs.get? .x18 := by
    unfold u1 regStep stage
    repeat rw [read_put_other _ _ _ _ (by decide)]
  have keep19 : u1.regs.get? .x19 = s.regs.get? .x19 := by
    unfold u1 regStep stage
    repeat rw [read_put_other _ _ _ _ (by decide)]
  have keep20 : u1.regs.get? .x20 = s.regs.get? .x20 := by
    unfold u1 regStep stage
    repeat rw [read_put_other _ _ _ _ (by decide)]
  refine ⟨t,?_,ready,r.trans keep18,saved.trans keep19,ring.trans keep20⟩
  have run := r0.1.append tail
  have first : (rxCall (buffers a) a.input.layout i).take 1 = [observe (address load.actualEntry 138) 138 s] := by
    simp only [rxCall,observe,e.width,e.entry,reg18 field]
    rfl
  rw [← first,List.take_append_drop] at run
  exact run

end Quic.ConnFree.RISCV64
