import Proofs.QuicConnFreeRISCV64Ready
import Proofs.QuicConnFreeRISCV64Held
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
variable {m : Bytes} {i j : Nat} {v : Address}

structure Staged (a : Invocation) (m : Bytes) (s : RAMMachine) (d : Nat) (v : Address) : Prop where
  control : Control a m s
  pc : s.regs.get? .PC = some (address (buffers a).entry d)
  arg : wordAt (bytes a s) (inputCell (buffers a)) = v

theorem Control.stage_mem (e : Loaded load a) (c : Control a m s)
    (mem : bytes a t = written (bytes a s) (inputCell (buffers a)) v) :
    View (buffers a) (bytes a t) m ∧
      Spill (saveBase (buffers a)) (saved a) (bytes a t) ∧
      wordAt (bytes a t) (inputCell (buffers a)) = v := by
  rw [mem]
  exact ⟨c.view.stack e.geometry (inputCell_fit e).read _,inputCell_store e c.spill _,wordWritten _ _ _⟩

theorem stage_slot (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 184)) (x : HasWord s 18 (BitVec.ofNat 64 i)) :
    LoopRegs a s → ∃ t, Runs a ((slotCall (buffers a)).take 1) s t ∧
      Staged a m t 186 (BitVec.ofNat 64 i) ∧ LoopRegs a t := by
  intro regs
  have p0 := c.atPC e (off := 184) pc
  have cell := inputCell_fit e
  have scope : canWrite (buffers a) (inputCell (buffers a)) 8 :=
    ⟨.inr rfl,cell.aligned,.inr cell.write⟩
  have run := one_store8 e p0 (by decide) (base := 2) (src := 18)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (inputCell (buffers a))
    c.sp x 112 rfl rfl scope cell.aligned
  let u := storeStep load.actualEntry 184 s (a.physical (inputCell (buffers a)))
    8 ((BitVec.ofNat 64 i).setWidth (8*8))
  have next : At (a := a) load u 186 := run.2
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u) next.frame scope (off := 184) (w := BitVec.ofNat 64 i) rfl
  obtain ⟨view,spill,input⟩ := c.stage_mem e (t := u) mem
  refine ⟨u,?_,⟨⟨f,view,spill,c.sp.storeKeep,c.state.storeKeep,c.conn.storeKeep⟩,?_,input⟩,
    regs.1.storeKeep,HasWord.storeKeep regs.2⟩
  · have path := run.1
    simp only [observe,e.width,reg2 c.sp] at path
    unfold slotCall; rw [e.entry]; exact path
  · rw [e.entry]; exact next.pc

end Quic.ConnFree.RISCV64
