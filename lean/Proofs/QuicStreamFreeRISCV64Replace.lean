import Proofs.QuicStreamFreeRISCV64Read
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

theorem replace_head (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 146)) (d : Directory a.input.layout m a.input.heap.start) :
    ∃ t, Runs a (replaceHead (buffers a) a.input.layout) s t ∧
      Control a ((Write.mk a.input.layout.root 8 (front a.input.layout.later)).apply m) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 202) := by
  have fit : a.input.layout.root + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.conn + 2520 ≤ (buffers a).extent := a.input.room.connection
    unfold Layout.root; omega
  have src : a.input.layout.stream + 24 + 8 ≤ (buffers a).extent := by
    have size : a.input.layout.stream + 352 ≤ (buffers a).extent := a.input.room.stream
    omega
  have next : readLE m (a.input.layout.stream + 24) 8 = front a.input.layout.later :=
    (Links.locate d.links).2.2.2.2.front_eq
  have small : front a.input.layout.later < 2^64 := by
    rw [← next]; exact Quic.StreamDropRx.readLE_bound _ _ _
  have p : At (a := a) load s 146 := c.atPC e pc
  have align : (a.input.layout.stream + 24) % 8 = 0 := by
    have := (Layout_align a.input.layout).1
    omega
  have r0 := one_load8 e p (by decide) (src := 18) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c.stream 24 rfl
    _ (ptr_add _ _ 24) ⟨.inr rfl,e.geometry.stateAligned src align,.inl (e.geometry.state src (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r0
  rw [c.read e src,next] at r0
  let u := regStep load.actualEntry 146 s 6 (BitVec.ofNat 64 (front a.input.layout.later))
  have p1 : At (a := a) load u 150 := r0.2
  have val : HasWord u 6 (BitVec.ofNat 64 (front a.input.layout.later)) := word_set (validReg _ (by decide)) _
  have conn : HasWord u 19 (ptr (buffers a) a.input.layout.conn) := c.conn.regKeep (by decide)
  have r1 := one_addi e p1 (by decide) (src := 19) (dst := 31)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg])
    _ conn 2047 rfl
  let y := regStep load.actualEntry 150 u 31 (ptr (buffers a) a.input.layout.conn + 2047)
  have p2 : At (a := a) load y 154 := r1.2
  have dest : HasWord y 31 (ptr (buffers a) a.input.layout.conn + 2047) := word_set (validReg _ (by decide)) _
  have arg : HasWord y 6 (BitVec.ofNat 64 (front a.input.layout.later)) := val.regKeep (by decide)
  have eq : (ptr (buffers a) a.input.layout.conn + 2047) + sign_extend (m := 64) (137 : BitVec 12) = ptr (buffers a) a.input.layout.root := by
    rw [BitVec.add_assoc]
    exact ptr_add _ _ 2184
  have alg : a.input.layout.root % 8 = 0 := by
    have al := (Layout_align a.input.layout).2.1
    unfold Layout.root
    omega
  have grant : canWrite (buffers a) (ptr (buffers a) a.input.layout.root) 8 :=
    ⟨.inr rfl,e.geometry.stateAligned fit alg,.inl (e.geometry.state fit (by decide))⟩
  obtain ⟨run,n⟩ := one_store8 e p2 (by decide)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ _ dest arg 137 rfl eq grant grant.2.1
  let t := storeStep load.actualEntry 154 y (a.physical (ptr (buffers a) a.input.layout.root)) 8
    ((BitVec.ofNat 64 (front a.input.layout.later)).setWidth (8 * 8))
  obtain ⟨frame,mem⟩ := store_at e (s := y) (c.frame.mem p2.frame rfl) n.frame
    grant (off := 154) (w := BitVec.ofNat 64 (front a.input.layout.later)) rfl
  obtain ⟨view,spill⟩ := c.stored e (t := t) fit small mem
  have ctl : Control a ((Write.mk a.input.layout.root 8 (front a.input.layout.later)).apply m) t :=
    ⟨frame,view,spill,((c.sp.regKeep (by decide)).regKeep (by decide)).storeKeep,((c.state.regKeep (by decide)).regKeep (by decide)).storeKeep,
      ((c.stream.regKeep (by decide)).regKeep (by decide)).storeKeep,((c.conn.regKeep (by decide)).regKeep (by decide)).storeKeep⟩
  have atEnd : At (a := a) load t 158 := n
  obtain ⟨jump,done⟩ := one_jal e atEnd (by decide) (dest := 202) 44 rfl
    (by unfold address; rw [BitVec.add_assoc]; rfl) (by decide)
  refine ⟨_,?_,ctl.transport done.frame rfl ctl.sp.jump ctl.state.jump ctl.stream.jump ctl.conn.jump,
    by rw [e.entry]; exact done.pc⟩
  have path := ((r0.1.append r1.1).append run).append jump
  have b : reg y .x31 = (ptr (buffers a) a.input.layout.conn + 2047) := by
    change y.regs.get? .x31 = some (ptr (buffers a) a.input.layout.conn + 2047) at dest
    simp [reg,dest]
  simp only [observe,e.width,b,reg18 c.stream,List.cons_append,List.nil_append] at path
  rw [BitVec.add_assoc (ptr (buffers a) a.input.layout.conn)] at path
  unfold replaceHead
  rw [e.entry]
  exact path

theorem replace_next (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 194)) (d : Directory a.input.layout m a.input.heap.start)
    (valid : i < a.input.layout.streams) (slot : HasWord s 10 (ptr (buffers a) (a.input.layout.slot i))) :
    ∃ t, Runs a (replaceNext (buffers a) a.input.layout i) s t ∧
      Control a ((Write.mk (a.input.layout.next i) 8 (front a.input.layout.later)).apply m) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 202) := by
  have fit : a.input.layout.next i + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.slot i + 352 ≤ (buffers a).extent := a.input.room.slot i valid
    unfold Layout.next; omega
  have src : a.input.layout.stream + 24 + 8 ≤ (buffers a).extent := by
    have size : a.input.layout.stream + 352 ≤ (buffers a).extent := a.input.room.stream
    omega
  have next : readLE m (a.input.layout.stream + 24) 8 = front a.input.layout.later :=
    (Links.locate d.links).2.2.2.2.front_eq
  have small : front a.input.layout.later < 2^64 := by
    rw [← next]; exact Quic.StreamDropRx.readLE_bound _ _ _
  have p : At (a := a) load s 194 := c.atPC e pc
  have align : (a.input.layout.stream + 24) % 8 = 0 := by
    have := (Layout_align a.input.layout).1
    omega
  have r0 := one_load8 e p (by decide) (src := 18) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c.stream 24 rfl
    _ (ptr_add _ _ 24) ⟨.inr rfl,e.geometry.stateAligned src align,.inl (e.geometry.state src (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r0
  rw [c.read e src,next] at r0
  let u := regStep load.actualEntry 194 s 6 (BitVec.ofNat 64 (front a.input.layout.later))
  have p1 : At (a := a) load u 198 := r0.2
  have val : HasWord u 6 (BitVec.ofNat 64 (front a.input.layout.later)) := word_set (validReg _ (by decide)) _
  have dest : HasWord u 10 (ptr (buffers a) (a.input.layout.slot i)) := slot.regKeep (by decide)
  have arg : HasWord u 6 (BitVec.ofNat 64 (front a.input.layout.later)) := val
  have eq : (ptr (buffers a) (a.input.layout.slot i)) + sign_extend (m := 64) (24 : BitVec 12) = ptr (buffers a) (a.input.layout.next i) := by
    exact ptr_add _ _ 24
  have alg : (a.input.layout.next i) % 8 = 0 := by
    have al := (Layout_align a.input.layout).2.2 i
    unfold Layout.next
    omega
  have grant : canWrite (buffers a) (ptr (buffers a) (a.input.layout.next i)) 8 :=
    ⟨.inr rfl,e.geometry.stateAligned fit alg,.inl (e.geometry.state fit (by decide))⟩
  obtain ⟨run,n⟩ := one_store8 e p1 (by decide)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ _ dest arg 24 rfl eq grant grant.2.1
  let t := storeStep load.actualEntry 198 u (a.physical (ptr (buffers a) (a.input.layout.next i))) 8
    ((BitVec.ofNat 64 (front a.input.layout.later)).setWidth (8 * 8))
  obtain ⟨frame,mem⟩ := store_at e (s := u) (c.frame.mem p1.frame rfl) n.frame
    grant (off := 198) (w := BitVec.ofNat 64 (front a.input.layout.later)) rfl
  obtain ⟨view,spill⟩ := c.stored e (t := t) fit small mem
  have ctl : Control a ((Write.mk (a.input.layout.next i) 8 (front a.input.layout.later)).apply m) t :=
    ⟨frame,view,spill,(c.sp.regKeep (by decide)).storeKeep,(c.state.regKeep (by decide)).storeKeep,
      (c.stream.regKeep (by decide)).storeKeep,(c.conn.regKeep (by decide)).storeKeep⟩
  refine ⟨t,?_,ctl,by rw [e.entry]; exact n.pc⟩
  have path := r0.1.append run
  have b : reg u .x10 = (ptr (buffers a) (a.input.layout.slot i)) := by
    change u.regs.get? .x10 = some (ptr (buffers a) (a.input.layout.slot i)) at dest
    simp [reg,dest]
  simp only [observe,e.width,b,reg18 c.stream,List.cons_append,List.nil_append] at path
  unfold replaceNext
  rw [e.entry]
  exact path

end Quic.StreamFree.RISCV64
