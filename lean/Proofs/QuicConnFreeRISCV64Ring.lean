import Proofs.QuicConnFreeRISCV64Test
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

theorem scale (v : Nat) : BitVec.ofNat 64 v <<< 7 = BitVec.ofNat 64 (128 * v) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, Nat.mul_comm, BitVec.ofNat_mul]
  rfl

theorem null_word {n : Nat} (small : n < 2^64) :
    BitVec.ofNat 64 n = 0 ↔ n = 0 := by
  constructor
  · intro eq
    have val := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at val
    exact val
  · rintro rfl; rfl

theorem scale_step (e : Loaded load a) (h : At (a := a) load s 68)
    (v : Address) (source : HasWord s 5 v) :
    let t := regStep load.actualEntry 68 s 5 (v <<< 7)
    Runs a [observe (address load.actualEntry 68) 68 s] s t ∧ At (a := a) load t 70 := by
  apply one_reg e h (by decide) (n := 5) (validReg _ (by decide)) (v <<< 7)
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have read := stage_reads load.actualEntry 68 5 v (.inr (validReg _ (by decide))) source
  change (execute_SHIFTIOP 7 (r (BitVec.ofNat 5 5)) (r (BitVec.ofNat 5 5)) .SLLI).run (stage load.actualEntry 68 s) = _
  simp only [execute_SHIFTIOP,run_bind,read,run_pure]
  erw [xregWrite _ 5 (validReg _ (by decide)) _]
  rfl

theorem load_ring (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 48))
    (read : readLE m (a.input.layout.conn + 2192) 8 = a.input.fields.ring) :
    ∃ t, Runs a ((ringTest (buffers a) a.input.layout).take 2) s t ∧ Control a m t ∧
      t.regs.get? .PC = some (address (buffers a).entry 56) ∧ Ring a t := by
  have fit : a.input.layout.conn + 2192 + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.conn + 2520 ≤ (buffers a).extent := a.input.room.connection
    omega
  have p0 := c.atPC e (off := 48) pc
  have small : a.input.fields.ring < 2^64 := by rw [← read]; exact Quic.StreamDropRx.readLE_bound _ _ _
  have r0 := one_addi e p0 (by decide) (src := 9) (dst := 31)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg]) _ c.conn 2047 rfl
  let u1 := regStep load.actualEntry 48 s 31 (ptr (buffers a) a.input.layout.conn + 2047)
  have p1 : At (a := a) load u1 52 := r0.2
  have point : HasWord u1 31 (ptr (buffers a) a.input.layout.conn + 2047) :=
    word_set (validReg _ (by decide)) _
  have aligned : (a.input.layout.conn + 2192) % 8 = 0 := by
    have := Layout_align a.input.layout
    omega
  have r1 := one_load8 e p1 (by decide) (src := 31) (dst := 20)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ point 145 rfl
    (ptr (buffers a) (a.input.layout.conn + 2192)) (by rw [BitVec.add_assoc]; exact ptr_add _ _ 2192)
    ⟨.inr rfl,e.geometry.stateAligned fit aligned,.inl (e.geometry.state fit (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have ctl1 : Control a m u1 := c.transport p1.frame rfl
    (c.sp.regKeep (by decide)) (c.state.regKeep (by decide)) (c.conn.regKeep (by decide))
  dsimp only at r1
  rw [ctl1.read e fit,read] at r1
  let u2 := regStep load.actualEntry 52 u1 20 (BitVec.ofNat 64 a.input.fields.ring)
  have p2 : At (a := a) load u2 56 := r1.2
  have ctl : Control a m u2 := ctl1.transport p2.frame rfl
    (ctl1.sp.regKeep (by decide)) (ctl1.state.regKeep (by decide)) (ctl1.conn.regKeep (by decide))
  have value : HasWord u2 20 (BitVec.ofNat 64 a.input.fields.ring) := word_set (validReg _ (by decide)) _
  refine ⟨u2,?_,ctl,by rw [e.entry]; exact p2.pc,value,small⟩
  have run := r0.1.append r1.1
  simp only [observe,e.width,reg31 point,List.cons_append,List.nil_append,BitVec.add_assoc] at run
  unfold ringTest; rw [e.entry]; exact run

theorem load_capacity (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 60)) (ring : Ring a s)
    (read : readLE m (a.input.layout.conn + 2200) 8 = a.input.fields.capacity) :
    ∃ t, Runs a ((historyTest (buffers a) a.input.layout a.input.fields.descriptor).take 2) s t ∧ Control a m t ∧
      t.regs.get? .PC = some (address (buffers a).entry 68) ∧ Ring a t ∧ HasWord t 5 (BitVec.ofNat 64 a.input.fields.capacity) := by
  have fit : a.input.layout.conn + 2200 + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.conn + 2520 ≤ (buffers a).extent := a.input.room.connection
    omega
  have p0 := c.atPC e (off := 60) pc
  have r0 := one_addi e p0 (by decide) (src := 9) (dst := 31)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg]) _ c.conn 2047 rfl
  let u1 := regStep load.actualEntry 60 s 31 (ptr (buffers a) a.input.layout.conn + 2047)
  have p1 : At (a := a) load u1 64 := r0.2
  have point : HasWord u1 31 (ptr (buffers a) a.input.layout.conn + 2047) :=
    word_set (validReg _ (by decide)) _
  have aligned : (a.input.layout.conn + 2200) % 8 = 0 := by
    have := Layout_align a.input.layout
    omega
  have r1 := one_load8 e p1 (by decide) (src := 31) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ point 153 rfl
    (ptr (buffers a) (a.input.layout.conn + 2200)) (by rw [BitVec.add_assoc]; exact ptr_add _ _ 2200)
    ⟨.inr rfl,e.geometry.stateAligned fit aligned,.inl (e.geometry.state fit (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have ctl1 : Control a m u1 := c.transport p1.frame rfl
    (c.sp.regKeep (by decide)) (c.state.regKeep (by decide)) (c.conn.regKeep (by decide))
  dsimp only at r1
  rw [ctl1.read e fit,read] at r1
  let u2 := regStep load.actualEntry 64 u1 5 (BitVec.ofNat 64 a.input.fields.capacity)
  have p2 : At (a := a) load u2 68 := r1.2
  have ctl : Control a m u2 := ctl1.transport p2.frame rfl
    (ctl1.sp.regKeep (by decide)) (ctl1.state.regKeep (by decide)) (ctl1.conn.regKeep (by decide))
  have value : HasWord u2 5 (BitVec.ofNat 64 a.input.fields.capacity) := word_set (validReg _ (by decide)) _
  refine ⟨u2,?_,ctl,by rw [e.entry]; exact p2.pc,⟨(ring.1.regKeep (by decide)).regKeep (by decide),ring.2⟩,value⟩
  have run := r0.1.append r1.1
  simp only [observe,e.width,reg31 point,List.cons_append,List.nil_append,BitVec.add_assoc] at run
  unfold historyTest; rw [e.entry]; exact run

end Quic.ConnFree.RISCV64
