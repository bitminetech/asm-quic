import Proofs.QuicSegmentAddRISCV64Live
import Proofs.QuicSegmentAddDelivery


noncomputable section
namespace Quic.SegmentAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


def writeLog (b : Buffers) : List Event :=
  [⟨b.entry + 196,4,[(.write,b.outcome,8)]⟩,
   ⟨b.entry + 200,4,[]⟩]

theorem writeScope (e : Loaded load a) :
    Scoped .linuxRV a.b (writeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 234 := rfl
  refine Scoped.cons (g.observed (d := 196) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,a.b.outcome,8) from .inl (outputInside a.b)))) ?_
  refine Scoped.cons (g.observed (d := 200) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem writeResult (e : Loaded load a) (h : Live a s 196) {w : Address}
    (value : HasWord s 5 (w)) :
    ∃ t, Runs a (writeLog a.b ++ exitLog a.b) s t ∧ Done 0 a (written (bytes a s) a.b.outcome w) t ∧
      bytes a t = written (bytes a s) a.b.outcome w := by
  have addZero : ∀ x : Address, x + 0 = x := fun _ => BitVec.add_zero _
  have first := outputInside a.b
  have spill := resultBank e.geometry h.bank w (fun i hi => (save_cell e i hi).read)
  have p69 : At (a := a) load s 196 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have align := e.geometry.resultAlign
  have wr : canWrite a.b a.b.outcome 8 := ⟨by decide,align,.inl first⟩
  obtain ⟨r0,p1⟩ := one_store8 e p69 (by decide) (base := 9) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ h.out value 0 rfl (addZero _) wr align
  let u := storeStep load.actualEntry 196 s (a.physical a.b.outcome) 8 (w.setWidth 64)
  change At (a := a) load u 200 at p1
  obtain ⟨f,eq⟩ := store_at e h.frame p1.frame wr (off := 196) (w := w) rfl
  have see : reg s .x9 = a.b.outcome := by
    have val : s.regs.get? .x9 = some a.b.outcome := h.out
    simp [reg,val]
  obtain ⟨r1,p2⟩ := one_addi e p1 (by decide) (src := 0) (dst := 10) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let v := regStep load.actualEntry 200 u 10 0
  change At (a := a) load v 202 at p2
  have run := r0.append r1
  simp only [observe,e.width,List.cons_append,List.nil_append,see] at run
  have path : Runs a (writeLog a.b) s v := by unfold writeLog;rw [e.entry];exact run
  have mem : bytes a v = written (bytes a s) a.b.outcome w := eq
  have epi : Epilogue a (written (bytes a s) a.b.outcome w) v := by
    rw [← mem]
    rw [← mem] at spill
    exact ⟨f.mem p2.frame rfl,fun _ _ => rfl,spill,h.stack.storeKeep.regKeep (by decide)⟩
  obtain ⟨t,exit,done,same⟩ := restore_exit (code := 0) e epi (by rw [show (buffers a).entry = _ from e.entry];exact p2.pc)
    (word_set (validReg _ (by decide)) _)
  exact ⟨t,path.append exit,done,same.trans mem⟩

end Quic.SegmentAdd.RISCV64
