import Proofs.QuicConnFreeRISCV64Loops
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

theorem wipe_tx (e : Loaded load a) (c : Control a m s) (ok : i < 3) (b : Cursor a s i)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 152)) :
    ∃ t, Runs a [⟨(buffers a).entry + 152, 4, [(.write, stateAt (buffers a) (a.input.layout.space i) + 368, 8)]⟩] s t ∧
      Control a ((zero ((a.input.layout.space i) + 368)).apply m) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 156) ∧ Cursor a t i := by
  have fit : (a.input.layout.space i) + 368 + 8 ≤ (buffers a).extent := by
    have bound : (a.input.layout.space i) + 496 ≤ (buffers a).extent := a.input.room.space i ok
    omega
  have p0 := c.atPC e (off := 152) pc
  have aligned : ((a.input.layout.space i) + 368) % 8 = 0 := by
    unfold Layout.space
    have := Layout_align a.input.layout
    omega
  have slot : canWrite (buffers a) (ptr (buffers a) ((a.input.layout.space i) + 368)) 8 :=
    ⟨.inr rfl,e.geometry.stateAligned fit aligned,.inl (e.geometry.state fit (by decide))⟩
  have run := one_store8 e p0 (by decide) (base := 18) (src := 0)
    (.inr (validReg _ (by decide))) (.inl rfl) _ 0 (ptr (buffers a) ((a.input.layout.space i) + 368)) b.1 rfl 368 rfl
    (ptr_add _ _ 368) slot slot.2.1
  let u := storeStep load.actualEntry 152 s (a.physical (ptr (buffers a) ((a.input.layout.space i) + 368))) 8 ((0#64).setWidth (8*8))
  have next : At (a := a) load u 156 := run.2
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u) next.frame slot (off := 152) (w := 0) rfl
  obtain ⟨view,spill⟩ := c.stored e (t := u) fit (n := 0) (by decide) mem
  refine ⟨u,?_,⟨f,view,spill,c.sp.storeKeep,c.state.storeKeep,c.conn.storeKeep⟩,
    by rw [e.entry]; exact next.pc,b.1.storeKeep,b.2.1.storeKeep,HasWord.storeKeep b.2.2⟩
  have path := run.1
  simp only [observe,e.width,reg18 b.1,List.cons_append,List.nil_append] at path
  rw [e.entry]
  exact path

theorem wipe_rx (e : Loaded load a) (c : Control a m s) (ok : i < 3) (b : Cursor a s i)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 156)) :
    ∃ t, Runs a [⟨(buffers a).entry + 156, 4, [(.write, stateAt (buffers a) (a.input.layout.space i) + 392, 8)]⟩] s t ∧
      Control a ((zero ((a.input.layout.space i) + 392)).apply m) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 160) ∧ Cursor a t i := by
  have fit : (a.input.layout.space i) + 392 + 8 ≤ (buffers a).extent := by
    have bound : (a.input.layout.space i) + 496 ≤ (buffers a).extent := a.input.room.space i ok
    omega
  have p0 := c.atPC e (off := 156) pc
  have aligned : ((a.input.layout.space i) + 392) % 8 = 0 := by
    unfold Layout.space
    have := Layout_align a.input.layout
    omega
  have slot : canWrite (buffers a) (ptr (buffers a) ((a.input.layout.space i) + 392)) 8 :=
    ⟨.inr rfl,e.geometry.stateAligned fit aligned,.inl (e.geometry.state fit (by decide))⟩
  have run := one_store8 e p0 (by decide) (base := 18) (src := 0)
    (.inr (validReg _ (by decide))) (.inl rfl) _ 0 (ptr (buffers a) ((a.input.layout.space i) + 392)) b.1 rfl 392 rfl
    (ptr_add _ _ 392) slot slot.2.1
  let u := storeStep load.actualEntry 156 s (a.physical (ptr (buffers a) ((a.input.layout.space i) + 392))) 8 ((0#64).setWidth (8*8))
  have next : At (a := a) load u 160 := run.2
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u) next.frame slot (off := 156) (w := 0) rfl
  obtain ⟨view,spill⟩ := c.stored e (t := u) fit (n := 0) (by decide) mem
  refine ⟨u,?_,⟨f,view,spill,c.sp.storeKeep,c.state.storeKeep,c.conn.storeKeep⟩,
    by rw [e.entry]; exact next.pc,b.1.storeKeep,b.2.1.storeKeep,HasWord.storeKeep b.2.2⟩
  have path := run.1
  simp only [observe,e.width,reg18 b.1,List.cons_append,List.nil_append] at path
  rw [e.entry]
  exact path

theorem wipe_tls (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 216)) :
    ∃ t, Runs a [⟨(buffers a).entry + 216, 4, [(.write, stateAt (buffers a) a.input.layout.conn + 2032, 8)]⟩] s t ∧
      Control a ((zero (a.input.layout.conn + 2032)).apply m) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 220) := by
  have fit : a.input.layout.conn + 2032 + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.conn + 2520 ≤ (buffers a).extent := a.input.room.connection
    omega
  have p0 := c.atPC e (off := 216) pc
  have aligned : (a.input.layout.conn + 2032) % 8 = 0 := by

    have := Layout_align a.input.layout
    omega
  have slot : canWrite (buffers a) (ptr (buffers a) (a.input.layout.conn + 2032)) 8 :=
    ⟨.inr rfl,e.geometry.stateAligned fit aligned,.inl (e.geometry.state fit (by decide))⟩
  have run := one_store8 e p0 (by decide) (base := 9) (src := 0)
    (.inr (validReg _ (by decide))) (.inl rfl) _ 0 (ptr (buffers a) (a.input.layout.conn + 2032)) c.conn rfl 2032 rfl
    (ptr_add _ _ 2032) slot slot.2.1
  let u := storeStep load.actualEntry 216 s (a.physical (ptr (buffers a) (a.input.layout.conn + 2032))) 8 ((0#64).setWidth (8*8))
  have next : At (a := a) load u 220 := run.2
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u) next.frame slot (off := 216) (w := 0) rfl
  obtain ⟨view,spill⟩ := c.stored e (t := u) fit (n := 0) (by decide) mem
  refine ⟨u,?_,⟨f,view,spill,c.sp.storeKeep,c.state.storeKeep,c.conn.storeKeep⟩,
    by rw [e.entry]; exact next.pc⟩
  have path := run.1
  simp only [observe,e.width,reg9 c.conn,List.cons_append,List.nil_append] at path
  rw [e.entry]
  exact path

theorem wipe_sent (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 220)) :
    ∃ t, Runs a [⟨(buffers a).entry + 220, 4, []⟩, ⟨(buffers a).entry + 224, 4, [(.write, stateAt (buffers a) a.input.layout.conn + 2192, 8)]⟩] s t ∧
      Control a ((zero (a.input.layout.conn + 2192)).apply m) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 228) := by
  have fit : a.input.layout.conn + 2192 + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.conn + 2520 ≤ (buffers a).extent := a.input.room.connection
    omega
  have p0 := c.atPC e (off := 220) pc
  have r0 := one_addi e p0 (by decide) (src := 9) (dst := 31)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg]) _ c.conn 2047 rfl
  let u1 := regStep load.actualEntry 220 s 31 (ptr (buffers a) a.input.layout.conn + 2047)
  have p1 : At (a := a) load u1 224 := r0.2
  have point : HasWord u1 31 (ptr (buffers a) a.input.layout.conn + 2047) :=
    word_set (validReg _ (by decide)) _
  have c1 : Control a m u1 := c.transport p1.frame rfl
    (c.sp.regKeep (by decide)) (c.state.regKeep (by decide)) (c.conn.regKeep (by decide))
  have aligned : (a.input.layout.conn + 2192) % 8 = 0 := by

    have := Layout_align a.input.layout
    omega
  have slot : canWrite (buffers a) (ptr (buffers a) (a.input.layout.conn + 2192)) 8 :=
    ⟨.inr rfl,e.geometry.stateAligned fit aligned,.inl (e.geometry.state fit (by decide))⟩
  have run := one_store8 e p1 (by decide) (base := 31) (src := 0)
    (.inr (validReg _ (by decide))) (.inl rfl) _ 0 (ptr (buffers a) (a.input.layout.conn + 2192)) point rfl 145 rfl
    (by rw [BitVec.add_assoc]; exact ptr_add _ _ 2192) slot slot.2.1
  let u := storeStep load.actualEntry 224 u1 (a.physical (ptr (buffers a) (a.input.layout.conn + 2192))) 8 ((0#64).setWidth (8*8))
  have next : At (a := a) load u 228 := run.2
  obtain ⟨f,mem⟩ := store_at e c1.frame (t := u) next.frame slot (off := 224) (w := 0) rfl
  obtain ⟨view,spill⟩ := c1.stored e (t := u) fit (n := 0) (by decide) mem
  refine ⟨u,?_,⟨f,view,spill,c1.sp.storeKeep,c1.state.storeKeep,c1.conn.storeKeep⟩,
    by rw [e.entry]; exact next.pc⟩
  have path := r0.1.append run.1
  simp only [observe,e.width,reg31 point,List.cons_append,List.nil_append,BitVec.add_assoc] at path
  rw [e.entry]
  exact path

theorem wipe_token (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 228)) :
    ∃ t, Runs a [⟨(buffers a).entry + 228, 4, [(.write, stateAt (buffers a) a.input.layout.conn + 328, 8)]⟩] s t ∧
      Control a ((zero (a.input.layout.conn + 328)).apply m) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 232) := by
  have fit : a.input.layout.conn + 328 + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.conn + 2520 ≤ (buffers a).extent := a.input.room.connection
    omega
  have p0 := c.atPC e (off := 228) pc
  have aligned : (a.input.layout.conn + 328) % 8 = 0 := by

    have := Layout_align a.input.layout
    omega
  have slot : canWrite (buffers a) (ptr (buffers a) (a.input.layout.conn + 328)) 8 :=
    ⟨.inr rfl,e.geometry.stateAligned fit aligned,.inl (e.geometry.state fit (by decide))⟩
  have run := one_store8 e p0 (by decide) (base := 9) (src := 0)
    (.inr (validReg _ (by decide))) (.inl rfl) _ 0 (ptr (buffers a) (a.input.layout.conn + 328)) c.conn rfl 328 rfl
    (ptr_add _ _ 328) slot slot.2.1
  let u := storeStep load.actualEntry 228 s (a.physical (ptr (buffers a) (a.input.layout.conn + 328))) 8 ((0#64).setWidth (8*8))
  have next : At (a := a) load u 232 := run.2
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u) next.frame slot (off := 228) (w := 0) rfl
  obtain ⟨view,spill⟩ := c.stored e (t := u) fit (n := 0) (by decide) mem
  refine ⟨u,?_,⟨f,view,spill,c.sp.storeKeep,c.state.storeKeep,c.conn.storeKeep⟩,
    by rw [e.entry]; exact next.pc⟩
  have path := run.1
  simp only [observe,e.width,reg9 c.conn,List.cons_append,List.nil_append] at path
  rw [e.entry]
  exact path

end Quic.ConnFree.RISCV64
