import Proofs.QuicStreamNewRISCV64Locate
import Proofs.QuicStreamNewRISCV64ConnIndexRun
import Proofs.QuicStreamNewRISCV64StreamIndexRun

noncomputable section
namespace Quic.StreamNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

variable {m : Bytes} {i : Nat}
variable {v : Address}

def connStageLog (p : Buffers) : List Event :=
  [⟨p.entry + 74, 2, [(.write, inputCell p, 8)]⟩]

theorem stage_conn (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 74)) (x : HasWord s 5 v)
    (conn : HasWord s 9 (ptr (buffers a) a.input.layout.base.conn))
    (req : HasWord s 8 ((buffers a).offset))
    (slot : HasWord s 20 (ptr (buffers a) (a.input.layout.base.slot i))) :
    ∃ t, Runs a (connStageLog (buffers a)) s t ∧
      Staged a m t 76 v ∧
      HasWord t 9 (ptr (buffers a) a.input.layout.base.conn) ∧
      HasWord t 8 ((buffers a).offset) ∧
      HasWord t 20 (ptr (buffers a) (a.input.layout.base.slot i)) := by
  have p0 := c.atPC e (off := 74) pc
  have cell := inputCell_fit e
  have scope : canWrite (buffers a) (inputCell (buffers a)) 8 :=
    ⟨.inr rfl,cell.aligned,.inr cell.write⟩
  have run := one_store8 e p0 (by decide) (base := 2) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (inputCell (buffers a))
    c.sp x 112 rfl rfl scope cell.aligned
  let u := storeStep load.actualEntry 74 s (a.physical (inputCell (buffers a)))
    8 ((v).setWidth (8*8))
  have next : At (a := a) load u 76 := run.2
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u) next.frame scope (off := 74) (w := v) rfl
  obtain ⟨view,spill,input⟩ := c.stage_mem e (t := u) mem
  refine ⟨u,?_,⟨⟨f,view,spill,c.sp.storeKeep,c.state.storeKeep⟩,?_,input⟩,conn.storeKeep,req.storeKeep,slot.storeKeep⟩
  · have path := run.1
    simp only [observe,e.width,reg2 c.sp] at path
    unfold connStageLog; rw [e.entry]; exact path
  · rw [e.entry]; exact next.pc

def indexStageLog (p : Buffers) : List Event :=
  [⟨p.entry + 174, 2, [(.write, inputCell p, 8)]⟩]

theorem stage_index (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 174)) (x : HasWord s 5 v)
    (conn : HasWord s 9 (ptr (buffers a) a.input.layout.base.conn)) :
    ∃ t, Runs a (indexStageLog (buffers a)) s t ∧
      Staged a m t 176 v ∧
      HasWord t 9 (ptr (buffers a) a.input.layout.base.conn) := by
  have p0 := c.atPC e (off := 174) pc
  have cell := inputCell_fit e
  have scope : canWrite (buffers a) (inputCell (buffers a)) 8 :=
    ⟨.inr rfl,cell.aligned,.inr cell.write⟩
  have run := one_store8 e p0 (by decide) (base := 2) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (inputCell (buffers a))
    c.sp x 112 rfl rfl scope cell.aligned
  let u := storeStep load.actualEntry 174 s (a.physical (inputCell (buffers a)))
    8 ((v).setWidth (8*8))
  have next : At (a := a) load u 176 := run.2
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u) next.frame scope (off := 174) (w := v) rfl
  obtain ⟨view,spill,input⟩ := c.stage_mem e (t := u) mem
  refine ⟨u,?_,⟨⟨f,view,spill,c.sp.storeKeep,c.state.storeKeep⟩,?_,input⟩,conn.storeKeep⟩
  · have path := run.1
    simp only [observe,e.width,reg2 c.sp] at path
    unfold indexStageLog; rw [e.entry]; exact path
  · rw [e.entry]; exact next.pc

end Quic.StreamNew.RISCV64
