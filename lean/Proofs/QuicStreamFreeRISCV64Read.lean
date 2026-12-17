import Proofs.QuicStreamFreeRISCV64Obtain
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

structure ReadHead (a : Invocation) (m : Bytes) (s : RAMMachine) (j : Nat) : Prop where
  control : Control a m s
  pc : s.regs.get? .PC = some (address (buffers a).entry 142)
  wanted : Wanted a s
  link : HasWord s 5  (BitVec.ofNat 64 j)

theorem read_head (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 132)) (value : mappedBytes (mapping a s) (outputCell (buffers a)) 8 = (BitVec.ofNat 64 a.input.layout.index))
    (link : readLE m a.input.layout.root 8 = j) :
    ∃ t, Runs a ((compareLog (buffers a) a.input.layout).take 3) s t ∧ ReadHead a m t j := by
  have fit : a.input.layout.root + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.conn + 2520 ≤ (buffers a).extent := a.input.room.connection
    unfold Layout.root; omega
  have p : At (a := a) load s 132 := c.atPC e pc
  have cell := outputCell_fit e
  have r0 := one_load8 e p (by decide) (src := 2) (dst := 20)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c.sp 120 rfl
    (outputCell (buffers a)) rfl ⟨.inr rfl,cell.aligned,.inr (.inr cell.read)⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r0
  rw [value] at r0
  let u := regStep load.actualEntry 132 s 20 (BitVec.ofNat 64 a.input.layout.index)
  have p1 : At (a := a) load u 134 := r0.2
  have res : HasWord u 20 (BitVec.ofNat 64 a.input.layout.index) := word_set (validReg _ (by decide)) _
  have conn : HasWord u 19 (ptr (buffers a) a.input.layout.conn) := c.conn.regKeep (by decide)
  have r1 := one_addi e p1 (by decide) (src := 19) (dst := 31)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg])
    _ conn 2047 rfl
  let y := regStep load.actualEntry 134 u 31 (ptr (buffers a) a.input.layout.conn + 2047)
  have p2 : At (a := a) load y 138 := r1.2
  have base : HasWord y 31 (ptr (buffers a) a.input.layout.conn + 2047) := word_set (validReg _ (by decide)) _
  have eq : (ptr (buffers a) a.input.layout.conn + 2047) + sign_extend (m := 64) (137 : BitVec 12) = ptr (buffers a) a.input.layout.root := by
    rw [BitVec.add_assoc]
    exact ptr_add _ _ 2184
  have alg : a.input.layout.root % 8 = 0 := by
    have al := (Layout_align a.input.layout).2.1
    unfold Layout.root
    omega
  have r2 := one_load8 e p2 (by decide) (src := 31) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ base 137 rfl _ eq
    ⟨.inr rfl,e.geometry.stateAligned fit alg,.inl (e.geometry.state fit (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have loadY : mappedBytes (mapping a y) (ptr (buffers a) a.input.layout.root) 8 = BitVec.ofNat 64 j :=
    (c.read e fit).trans (congrArg (BitVec.ofNat 64) link)
  dsimp only at r2
  rw [loadY] at r2
  let z := regStep load.actualEntry 138 y 5 (BitVec.ofNat 64 j)
  have p3 : At (a := a) load z 142 := r2.2
  have ctl : Control a m z := c.transport p3.frame rfl
    (((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
    (((c.stream.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (((c.conn.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have got : HasWord z 20 (BitVec.ofNat 64 a.input.layout.index) :=
    ((res.regKeep (by decide)).regKeep (by decide))
  refine ⟨z,?_,ctl,by rw [e.entry]; exact p3.pc,got,
    word_set (validReg _ (by decide)) _⟩
  have path := (r0.1.append r1.1).append r2.1
  have b : reg y .x31 = (ptr (buffers a) a.input.layout.conn + 2047) := by
    change y.regs.get? .x31 = some (ptr (buffers a) a.input.layout.conn + 2047) at base
    simp [reg,base]
  simp only [observe,e.width,b,reg2 c.sp,List.cons_append,List.nil_append] at path
  rw [BitVec.add_assoc (ptr (buffers a) a.input.layout.conn)] at path
  unfold compareLog
  rw [e.entry]
  exact path

structure ReadNext (a : Invocation) (m : Bytes) (s : RAMMachine) (i j : Nat) : Prop where
  control : Control a m s
  pc : s.regs.get? .PC = some (address (buffers a).entry 190)
  wanted : Wanted a s
  link : HasWord s 5  (BitVec.ofNat 64 j)
  slot : HasWord s 10 (ptr (buffers a) (a.input.layout.slot i))

theorem read_next (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 182)) (value : mappedBytes (mapping a s) (outputCell (buffers a)) 8 = (BitVec.ofNat 64 (a.input.layout.slot i)))
    (valid : i < a.input.layout.streams) (wanted : Wanted a s)
    (link : readLE m (a.input.layout.next i) 8 = j) :
    ∃ t, Runs a ((nextLog (buffers a) a.input.layout i).take 3) s t ∧ ReadNext a m t i j := by
  have fit : a.input.layout.next i + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.slot i + 352 ≤ (buffers a).extent := a.input.room.slot i valid
    unfold Layout.next; omega
  have p : At (a := a) load s 182 := c.atPC e pc
  have cell := outputCell_fit e
  have r0 := one_load8 e p (by decide) (src := 2) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c.sp 120 rfl
    (outputCell (buffers a)) rfl ⟨.inr rfl,cell.aligned,.inr (.inr cell.read)⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r0
  rw [value] at r0
  let u := regStep load.actualEntry 182 s 10 (BitVec.ofNat 64 (a.input.layout.slot i))
  have p1 : At (a := a) load u 184 := r0.2
  have res : HasWord u 10 (BitVec.ofNat 64 (a.input.layout.slot i)) := word_set (validReg _ (by decide)) _
  unfold Wanted at wanted
  have st : HasWord u 25 (buffers a).state := c.state.regKeep (by decide)
  have r1 := one_add e p1 (by decide) (lhs := 10) (rhs := 25) (dst := 10)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ res st rfl
  dsimp only at r1
  rw [BitVec.add_comm (BitVec.ofNat 64 (a.input.layout.slot i))] at r1
  let y := regStep load.actualEntry 184 u 10 (ptr (buffers a) (a.input.layout.slot i))
  have p2 : At (a := a) load y 186 := r1.2
  have base : HasWord y 10 (ptr (buffers a) (a.input.layout.slot i)) := word_set (validReg _ (by decide)) _
  have eq : (ptr (buffers a) (a.input.layout.slot i)) + sign_extend (m := 64) (24 : BitVec 12) = ptr (buffers a) (a.input.layout.next i) := by
    exact ptr_add _ _ 24
  have alg : (a.input.layout.next i) % 8 = 0 := by
    have al := (Layout_align a.input.layout).2.2 i
    unfold Layout.next
    omega
  have r2 := one_load8 e p2 (by decide) (src := 10) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ base 24 rfl _ eq
    ⟨.inr rfl,e.geometry.stateAligned fit alg,.inl (e.geometry.state fit (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have loadY : mappedBytes (mapping a y) (ptr (buffers a) (a.input.layout.next i)) 8 = BitVec.ofNat 64 j :=
    (c.read e fit).trans (congrArg (BitVec.ofNat 64) link)
  dsimp only at r2
  rw [loadY] at r2
  let z := regStep load.actualEntry 186 y 5 (BitVec.ofNat 64 j)
  have p3 : At (a := a) load z 190 := r2.2
  have ctl : Control a m z := c.transport p3.frame rfl
    (((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
    (((c.stream.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (((c.conn.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have got : HasWord z 20 (BitVec.ofNat 64 a.input.layout.index) :=
    (((wanted.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  refine ⟨z,?_,ctl,by rw [e.entry]; exact p3.pc,got,
    word_set (validReg _ (by decide)) _,base.regKeep (by decide)⟩
  have path := (r0.1.append r1.1).append r2.1
  have b : reg y .x10 = (ptr (buffers a) (a.input.layout.slot i)) := by
    change y.regs.get? .x10 = some (ptr (buffers a) (a.input.layout.slot i)) at base
    simp [reg,base]
  simp only [observe,e.width,b,reg2 c.sp,List.cons_append,List.nil_append] at path
  unfold nextLog
  rw [e.entry]
  exact path

end Quic.StreamFree.RISCV64
