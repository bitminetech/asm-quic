import Proofs.QuicConnFreeRISCV64Ready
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

theorem spaces (e : Loaded load a) (c : Ready a .spaces m s) :
    ∃ t, Runs a (spaceStart (buffers a)) s t ∧ Ready a (.tx 0) m t := by
  have h := c.control
  have p0 := h.atPC e (off := 118) c.pc
  have r0 := one_addi e p0 (by decide) (src := 9) (dst := 18)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall]) _ h.conn 344 rfl
  have add : ptr (buffers a) a.input.layout.conn + sign_extend (m := 64) (344 : BitVec 12) =
      ptr (buffers a) (a.input.layout.space 0) := ptr_add _ _ 344
  rw [add] at r0
  let u1 := regStep load.actualEntry 118 s 18 (ptr (buffers a) (a.input.layout.space 0))
  have p1 : At (a := a) load u1 122 := r0.2
  have point : HasWord u1 18 (ptr (buffers a) (a.input.layout.space 0)) :=
    word_set (validReg _ (by decide)) _
  have r1 := one_addi e p1 (by decide) (src := 0) (dst := 19)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall]) 0#64 rfl 3 rfl
  let u2 := regStep load.actualEntry 122 u1 19 3
  have p2 : At (a := a) load u2 124 := r1.2
  have ctl : Control a m u2 := h.transport p2.frame rfl
    ((h.sp.regKeep (by decide)).regKeep (by decide)) ((h.state.regKeep (by decide)).regKeep (by decide))
    ((h.conn.regKeep (by decide)).regKeep (by decide))
  have ring : HasWord s 20 (BitVec.ofNat 64 a.input.fields.ring) := c.locals
  have count : HasWord u2 19 3 := word_set (validReg _ (by decide)) _
  refine ⟨u2,?_,ctl,?_,point.regKeep (by decide),count,(ring.regKeep (by decide)).regKeep (by decide)⟩
  · have run := r0.1.append r1.1
    simp only [observe,e.width,List.cons_append,List.nil_append] at run
    unfold spaceStart; rw [e.entry]; exact run
  · unfold position; rw [e.entry]; exact p2.pc

theorem head (e : Loaded load a) (c : Ready a .head m s)
    (read : readLE m a.input.layout.base.root 8 = i) :
    ∃ t, Runs a (readHead (buffers a) a.input.layout) s t ∧ Ready a (.loop i) m t := by
  have h := c.control
  have fit : a.input.layout.conn + 2184 + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.conn + 2520 ≤ (buffers a).extent := a.input.room.connection
    omega
  have small : i < 2^64 := by rw [← read]; exact Quic.StreamDropRx.readLE_bound _ _ _
  change readLE m (a.input.layout.conn + 2184) 8 = i at read
  have p0 := h.atPC e (off := 170) c.pc
  have r0 := one_addi e p0 (by decide) (src := 9) (dst := 31)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg]) _ h.conn 2047 rfl
  let u1 := regStep load.actualEntry 170 s 31 (ptr (buffers a) a.input.layout.conn + 2047)
  have p1 : At (a := a) load u1 174 := r0.2
  have point : HasWord u1 31 (ptr (buffers a) a.input.layout.conn + 2047) :=
    word_set (validReg _ (by decide)) _
  have align : (a.input.layout.conn + 2184) % 8 = 0 := by
    have := Layout_align a.input.layout
    omega
  have r1 := one_load8 e p1 (by decide) (src := 31) (dst := 18)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ point 137 rfl
    (ptr (buffers a) (a.input.layout.conn + 2184)) (by rw [BitVec.add_assoc]; exact ptr_add _ _ 2184)
    ⟨.inr rfl,e.geometry.stateAligned fit align,.inl (e.geometry.state fit (by decide))⟩
    (.inl (by simp [xreg,duringCall]))
  have ctl1 : Control a m u1 := h.transport p1.frame rfl
    (h.sp.regKeep (by decide)) (h.state.regKeep (by decide)) (h.conn.regKeep (by decide))
  dsimp only at r1
  rw [ctl1.read e fit,read] at r1
  let u2 := regStep load.actualEntry 174 u1 18 (BitVec.ofNat 64 i)
  have p2 : At (a := a) load u2 178 := r1.2
  have ctl : Control a m u2 := ctl1.transport p2.frame rfl
    (ctl1.sp.regKeep (by decide)) (ctl1.state.regKeep (by decide)) (ctl1.conn.regKeep (by decide))
  have index : HasWord u2 18 (BitVec.ofNat 64 i) := word_set (validReg _ (by decide)) _
  have ring : HasWord s 20 (BitVec.ofNat 64 a.input.fields.ring) := c.locals.2
  refine ⟨u2,?_,ctl,?_,index,small,(c.locals.1.regKeep (by decide)).regKeep (by decide),
    (ring.regKeep (by decide)).regKeep (by decide)⟩
  · have run := r0.1.append r1.1
    simp only [observe,e.width,reg31 point,List.cons_append,List.nil_append,BitVec.add_assoc] at run
    unfold readHead; rw [e.entry]; exact run
  · unfold position; rw [e.entry]; exact p2.pc

end Quic.ConnFree.RISCV64
