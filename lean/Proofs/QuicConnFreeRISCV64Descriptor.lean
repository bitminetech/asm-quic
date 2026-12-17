import Proofs.QuicConnFreeRISCV64Null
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

theorem ring_base (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 68)) (ring : Ring a s)
    (cap : HasWord s 5 (BitVec.ofNat 64 a.input.fields.capacity))
    : ∃ t, Runs a (((historyTest (buffers a) a.input.layout a.input.fields.descriptor).drop 2).take 2) s t ∧
      Control a m t ∧ t.regs.get? .PC = some (address (buffers a).entry 74) ∧ Ring a t ∧
      HasWord t 6 (ptr (buffers a) a.input.fields.ring) ∧
      HasWord t 5 (BitVec.ofNat 64 (128 * a.input.fields.capacity)) := by
  have p0 := c.atPC e (off := 68) pc
  have r0 := scale_step e p0 _ cap
  dsimp only at r0
  rw [scale] at r0
  let u1 := regStep load.actualEntry 68 s 5 (BitVec.ofNat 64 (128 * a.input.fields.capacity))
  have p1 : At (a := a) load u1 70 := r0.2
  have stride : HasWord u1 5 (BitVec.ofNat 64 (128 * a.input.fields.capacity)) := word_set (validReg _ (by decide)) _
  have state1 : HasWord u1 25 (buffers a).state := c.state.regKeep (by decide)
  have ring1 : HasWord u1 20 (BitVec.ofNat 64 a.input.fields.ring) := ring.1.regKeep (by decide)
  have r1 := one_add e p1 (by decide) (lhs := 25) (rhs := 20) (dst := 6)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ state1 ring1 rfl
  let u2 := regStep load.actualEntry 70 u1 6 (ptr (buffers a) a.input.fields.ring)
  have p2 : At (a := a) load u2 74 := r1.2
  have start : HasWord u2 6 (ptr (buffers a) a.input.fields.ring) := word_set (validReg _ (by decide)) _
  have stride2 : HasWord u2 5 (BitVec.ofNat 64 (128 * a.input.fields.capacity)) := stride.regKeep (by decide)
  have ctl : Control a m u2 := c.transport p2.frame rfl
    ((c.sp.regKeep (by decide)).regKeep (by decide)) (state1.regKeep (by decide))
    ((c.conn.regKeep (by decide)).regKeep (by decide))
  refine ⟨u2,?_,ctl,by rw [e.entry]; exact p2.pc,⟨ring1.regKeep (by decide),ring.2⟩,start,stride2⟩
  have run := r0.1.append r1.1
  simp only [observe,e.width,List.cons_append,List.nil_append] at run
  unfold historyTest; rw [e.entry]; exact run

theorem descriptor (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 68)) (ring : Ring a s)
    (cap : HasWord s 5 (BitVec.ofNat 64 a.input.fields.capacity))
    (fit : a.input.fields.descriptor + 24 ≤ (buffers a).extent)
    (aligned : a.input.fields.descriptor % 8 = 0)
    (read : readLE m a.input.fields.descriptor 8 = a.input.fields.history) :
    ∃ t, Runs a (((historyTest (buffers a) a.input.layout a.input.fields.descriptor).drop 2).take 4) s t ∧
      Control a m t ∧ t.regs.get? .PC = some (address (buffers a).entry 80) ∧
      Ring a t ∧ HasWord t 10 (BitVec.ofNat 64 a.input.fields.history) := by
  have bound : a.input.fields.descriptor + 8 ≤ (buffers a).extent := by omega
  obtain ⟨u2,init,ctl,pc2,ring2,start,stride2⟩ := ring_base e c pc ring cap
  have p2 := ctl.atPC e (off := 74) pc2
  have r2 := one_add e p2 (by decide) (lhs := 6) (rhs := 5) (dst := 6)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ start stride2 rfl
  rw [ptr_add] at r2
  let u3 := regStep load.actualEntry 74 u2 6 (ptr (buffers a) a.input.fields.descriptor)
  have p3 : At (a := a) load u3 76 := r2.2
  have loc : HasWord u3 6 (ptr (buffers a) a.input.fields.descriptor) := word_set (validReg _ (by decide)) _
  have r3 := one_load8 e p3 (by decide) (src := 6) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ loc 0 rfl
    (ptr (buffers a) a.input.fields.descriptor) (by change _ + 0#64 = _; rw [BitVec.add_zero])
    ⟨.inr rfl,e.geometry.stateAligned bound aligned,.inl (e.geometry.state bound (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have ctl3 : Control a m u3 := ctl.transport p3.frame rfl
    (ctl.sp.regKeep (by decide)) (ctl.state.regKeep (by decide)) (ctl.conn.regKeep (by decide))
  dsimp only at r3
  rw [ctl3.read e bound,read] at r3
  let u4 := regStep load.actualEntry 76 u3 10 (BitVec.ofNat 64 a.input.fields.history)
  have p4 : At (a := a) load u4 80 := r3.2
  have ctl4 : Control a m u4 := ctl3.transport p4.frame rfl (ctl3.sp.regKeep (by decide))
    (ctl3.state.regKeep (by decide)) (ctl3.conn.regKeep (by decide))
  have value : HasWord u4 10 (BitVec.ofNat 64 a.input.fields.history) := word_set (validReg _ (by decide)) _
  refine ⟨u4,?_,ctl4,by rw [e.entry]; exact p4.pc,
    ⟨(ring2.1.regKeep (by decide)).regKeep (by decide),ring2.2⟩,value⟩
  have run := r2.1.append r3.1
  simp only [observe,e.width,reg6 loc,List.cons_append,List.nil_append] at run
  have tail : Runs a (((historyTest (buffers a) a.input.layout a.input.fields.descriptor).drop 4).take 2) u2 u4 := by
    unfold historyTest; rw [e.entry]; exact run
  exact init.append tail

end Quic.ConnFree.RISCV64
