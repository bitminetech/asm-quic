import Proofs.QuicRecordSentScope
import Proofs.QuicRecordSentRISCV64Return

noncomputable section
namespace Quic.RecordSent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


theorem return_scope (e : Loaded load a) : Scoped .linuxRV a.b (exitLog a.b) := by
  have size : (a.b.code .linuxRV).size = 268 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 236) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr (save_cell e 0 (by simp [saved])).read)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 238) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr (save_cell e 1 (by simp [saved])).read)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 240) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr (save_cell e 2 (by simp [saved])).read)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 242) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr (save_cell e 3 (by simp [saved])).read)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 244) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr (save_cell e 4 (by simp [saved])).read)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 246) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr (save_cell e 5 (by simp [saved])).read)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 248) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr (save_cell e 6 (by simp [saved])).read)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 250) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr (save_cell e 7 (by simp [saved])).read)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 252) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr (save_cell e 8 (by simp [saved])).read)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 254) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr (save_cell e 9 (by simp [saved])).read)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 256) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr (save_cell e 10 (by simp [saved])).read)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 258) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr (save_cell e 11 (by simp [saved])).read)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 260) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr (save_cell e 12 (by simp [saved])).read)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 262) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 264) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def finalLog (b : Buffers) : List Event :=
  ⟨b.entry + 234, 2, []⟩ :: exitLog b

theorem final_scope (e : Loaded load a) : Scoped .linuxRV a.b (finalLog a.b) := by
  have size : (a.b.code .linuxRV).size = 268 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 234) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  exact return_scope e

theorem finish {m : Bytes} (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (a.b.entry + 234)) :
    ∃ t, Runs a (finalLog a.b) s t ∧ Done a m t := by
  have start := one_addi e (c.atPC e (off := 234) pc) (by decide) (src := 0) (dst := 10)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u := regStep load.actualEntry 234 s 10 0
  have next : At (a := a) load u 236 := start.2
  have ctrl : Control a m u :=
    ⟨c.frame.mem next.frame rfl,c.view,c.spill,c.sp.regKeep (by decide),
      c.state.regKeep (by decide),c.request.regKeep (by decide),c.conn.regKeep (by decide)⟩
  have pcNext : u.regs.get? .PC = some (address (buffers a).entry 236) := by
    unfold buffers;rw [e.entry];exact next.pc
  obtain ⟨t,run,h,_⟩ := restore_exit e ctrl pcNext (word_set (validReg _ (by decide)) _)
  refine ⟨t,?_,h⟩
  have path := start.1.append run
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  rw [finalLog,e.entry];exact path

end Quic.RecordSent.RISCV64
