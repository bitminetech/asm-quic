import Proofs.QuicConnFreeRISCV64ChildLoaded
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

variable {j : Nat}

structure ReadNext (a : Invocation) (m : Bytes) (s : RAMMachine) (i j : Nat) : Prop where
  control : Control a m s
  pc : s.regs.get? .PC = some (address (buffers a).entry 206)
  offset : wordAt (bytes a s) (outputCell (buffers a)) = BitVec.ofNat 64 (a.input.layout.base.slot i)
  link : HasWord s 18  (BitVec.ofNat 64 j)
  kept : LoopRegs a s
  slot : HasWord s 10 (ptr (buffers a) (a.input.layout.base.slot i))

theorem read_next (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 198)) (value : mappedBytes (mapping a s) (outputCell (buffers a)) 8 = (BitVec.ofNat 64 (a.input.layout.base.slot i)))
    (valid : i < a.input.layout.streams)
    (kept : LoopRegs a s) (link : readLE m (a.input.layout.base.next i) 8 = j) :
    ∃ t, Runs a ((streamCall (buffers a) a.input.layout i).take 3) s t ∧ ReadNext a m t i j := by
  have fit : a.input.layout.base.next i + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.base.slot i + 352 ≤ (buffers a).extent := a.input.room.slot i valid
    unfold StreamFree.Layout.next; omega
  have p : At (a := a) load s 198 := c.atPC e pc
  have cell := outputCell_fit e
  have r0 := one_load8 e p (by decide) (src := 2) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c.sp 120 rfl
    (outputCell (buffers a)) rfl ⟨.inr rfl,cell.aligned,.inr (.inr cell.read)⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r0
  rw [value] at r0
  let u := regStep load.actualEntry 198 s 10 (BitVec.ofNat 64 (a.input.layout.base.slot i))
  have p1 : At (a := a) load u 200 := r0.2
  have res : HasWord u 10 (BitVec.ofNat 64 (a.input.layout.base.slot i)) := word_set (validReg _ (by decide)) _
  have st : HasWord u 25 (buffers a).state := c.state.regKeep (by decide)
  have r1 := one_add e p1 (by decide) (lhs := 10) (rhs := 25) (dst := 10)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ res st rfl
  dsimp only at r1
  rw [BitVec.add_comm (BitVec.ofNat 64 (a.input.layout.base.slot i))] at r1
  let y := regStep load.actualEntry 200 u 10 (ptr (buffers a) (a.input.layout.base.slot i))
  have p2 : At (a := a) load y 202 := r1.2
  have base : HasWord y 10 (ptr (buffers a) (a.input.layout.base.slot i)) := word_set (validReg _ (by decide)) _
  have eq : (ptr (buffers a) (a.input.layout.base.slot i)) + sign_extend (m := 64) (24 : BitVec 12) = ptr (buffers a) (a.input.layout.base.next i) := by
    exact ptr_add _ _ 24
  have alg : (a.input.layout.base.next i) % 8 = 0 := by
    have al := (StreamFree.Registered.Layout_align a.input.layout.base).2.2 i
    unfold StreamFree.Layout.next
    omega
  have r2 := one_load8 e p2 (by decide) (src := 10) (dst := 18)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ base 24 rfl _ eq
    ⟨.inr rfl,e.geometry.stateAligned fit alg,.inl (e.geometry.state fit (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have loadY : mappedBytes (mapping a y) (ptr (buffers a) (a.input.layout.base.next i)) 8 = BitVec.ofNat 64 j :=
    (c.read e fit).trans (congrArg (BitVec.ofNat 64) link)
  dsimp only at r2
  rw [loadY] at r2
  let z := regStep load.actualEntry 202 y 18 (BitVec.ofNat 64 j)
  have p3 : At (a := a) load z 206 := r2.2
  have ctl : Control a m z := c.transport p3.frame rfl
    (((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
    (((c.conn.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have ring : HasWord s 20 (BitVec.ofNat 64 a.input.fields.ring) := kept.2
  have offset := (mappedWord cell.fit (show bytes a s = bytes a s from rfl)).symm.trans value
  refine ⟨z,?_,ctl,by rw [e.entry]; exact p3.pc,offset,
    word_set (validReg _ (by decide)) _,⟨(((kept.1.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),
      (((ring.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))⟩,base.regKeep (by decide)⟩
  have path := (r0.1.append r1.1).append r2.1
  have b : reg y .x10 = (ptr (buffers a) (a.input.layout.base.slot i)) := by
    change y.regs.get? .x10 = some (ptr (buffers a) (a.input.layout.base.slot i)) at base
    simp [reg,base]
  simp only [observe,e.width,b,reg2 c.sp,List.cons_append,List.nil_append] at path
  unfold streamCall
  rw [e.entry]
  exact path

end Quic.ConnFree.RISCV64
