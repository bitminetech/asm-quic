import Proofs.QuicStreamNewRISCV64Table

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

def strideLog (p : Buffers) : List Event :=
  [⟨p.entry + 50, 2, [(.write, inputCell p, 8)]⟩]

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

theorem stage_stride (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 50)) (x : HasWord s 5 352#64)
    (req : HasWord s 8 ((buffers a).offset))
    (base : HasWord s 20 (ptr (buffers a) a.input.layout.base.table))
    (a0 : HasWord s 10 (ptr (buffers a) a.input.layout.base.table))
    (a1 : HasWord s 11 ((buffers a).state + 936)) :
    ∃ t, Runs a (strideLog (buffers a)) s t ∧
      Staged a m t 52 352#64 ∧
      HasWord t 8 ((buffers a).offset) ∧
      HasWord t 20 (ptr (buffers a) a.input.layout.base.table) ∧
      HasWord t 10 (ptr (buffers a) a.input.layout.base.table) ∧
      HasWord t 11 ((buffers a).state + 936) := by
  have p0 := c.atPC e (off := 50) pc
  have cell := inputCell_fit e
  have scope : canWrite (buffers a) (inputCell (buffers a)) 8 :=
    ⟨.inr rfl,cell.aligned,.inr cell.write⟩
  have run := one_store8 e p0 (by decide) (base := 2) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (inputCell (buffers a))
    c.sp x 112 rfl rfl scope cell.aligned
  let u := storeStep load.actualEntry 50 s (a.physical (inputCell (buffers a)))
    8 ((352#64).setWidth (8*8))
  have next : At (a := a) load u 52 := run.2
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u) next.frame scope (off := 50) (w := 352#64) rfl
  obtain ⟨view,spill,input⟩ := c.stage_mem e (t := u) mem
  refine ⟨u,?_,⟨⟨f,view,spill,c.sp.storeKeep,c.state.storeKeep⟩,?_,input⟩,
    req.storeKeep,base.storeKeep,a0.storeKeep,a1.storeKeep⟩
  · have path := run.1
    simp only [observe,e.width,reg2 c.sp] at path
    unfold strideLog; rw [e.entry]; exact path
  · rw [e.entry]; exact next.pc

end Quic.StreamNew.RISCV64
