import Proofs.QuicOnStreamWriteRISCV64Return

noncomputable section
namespace Quic.OnStreamWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


theorem return_scope (e : Loaded load a) : Scoped .linuxRV a.b (exitLog a.b) := by
  have cell73 : inside (a.b.stack .linuxRV) (frameBase a.b + 0) 8 := by
    rw [frame_eq a.b]
    exact Geometry.inStack (e.geometry.frameWord (off := 0) (w := 8)
      (by decide) (by decide))
  have cell74 : inside (a.b.stack .linuxRV) (frameBase a.b + 8) 8 := by
    rw [frame_eq a.b]
    exact Geometry.inStack (e.geometry.frameWord (off := 8) (w := 8)
      (by decide) (by decide))
  have cell75 : inside (a.b.stack .linuxRV) (frameBase a.b + 16) 8 := by
    rw [frame_eq a.b]
    exact Geometry.inStack (e.geometry.frameWord (off := 16) (w := 8)
      (by decide) (by decide))
  have cell76 : inside (a.b.stack .linuxRV) (frameBase a.b + 24) 8 := by
    rw [frame_eq a.b]
    exact Geometry.inStack (e.geometry.frameWord (off := 24) (w := 8)
      (by decide) (by decide))
  have cell77 : inside (a.b.stack .linuxRV) (frameBase a.b + 32) 8 := by
    rw [frame_eq a.b]
    exact Geometry.inStack (e.geometry.frameWord (off := 32) (w := 8)
      (by decide) (by decide))
  have cell78 : inside (a.b.stack .linuxRV) (frameBase a.b + 40) 8 := by
    rw [frame_eq a.b]
    exact Geometry.inStack (e.geometry.frameWord (off := 40) (w := 8)
      (by decide) (by decide))
  have cell79 : inside (a.b.stack .linuxRV) (frameBase a.b + 48) 8 := by
    rw [frame_eq a.b]
    exact Geometry.inStack (e.geometry.frameWord (off := 48) (w := 8)
      (by decide) (by decide))
  have cell80 : inside (a.b.stack .linuxRV) (frameBase a.b + 56) 8 := by
    rw [frame_eq a.b]
    exact Geometry.inStack (e.geometry.frameWord (off := 56) (w := 8)
      (by decide) (by decide))
  have cell81 : inside (a.b.stack .linuxRV) (frameBase a.b + 64) 8 := by
    rw [frame_eq a.b]
    exact Geometry.inStack (e.geometry.frameWord (off := 64) (w := 8)
      (by decide) (by decide))
  have cell82 : inside (a.b.stack .linuxRV) (frameBase a.b + 72) 8 := by
    rw [frame_eq a.b]
    exact Geometry.inStack (e.geometry.frameWord (off := 72) (w := 8)
      (by decide) (by decide))
  have size : (a.b.code .linuxRV).size = 244 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 218) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell73)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 220) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell74)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 222) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell75)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 224) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell76)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 226) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell77)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 228) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell78)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 230) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell79)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 232) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell80)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 234) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell81)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 236) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell82)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 238) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 240) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def finalLog (b : Buffers) : List Event :=
  ⟨b.entry + 216, 4, []⟩ :: exitLog b

theorem final_scope (e : Loaded load a) : Scoped .linuxRV a.b (finalLog a.b) := by
  have size : (a.b.code .linuxRV).size = 244 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 216) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact return_scope e

theorem finish {m : Bytes} (e : Loaded load a) (c : Restorable a m s)
    (pc : s.regs.get? .PC = some (a.b.entry + 216)) :
    ∃ t, Runs a (finalLog a.b) s t ∧ Done a m t := by
  have start := one_addi e (c.atPC e (off := 216) pc) (by decide) (src := 0) (dst := 10)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u := regStep load.actualEntry 216 s 10 0
  have next : At (a := a) load u 218 := start.2
  have ctrl : Restorable a m u :=
    ⟨c.frame.mem next.frame rfl,c.view,c.spill,c.sp.regKeep (by decide)⟩
  have pcNext : u.regs.get? .PC = some (address (buffers a).entry 218) := by
    unfold buffers;rw [e.entry];exact next.pc
  obtain ⟨t,run,h,_⟩ := restore_exit e ctrl pcNext (word_set (validReg _ (by decide)) _)
  refine ⟨t,?_,h⟩
  have path := start.1.append run
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  rw [finalLog,e.entry];exact path

end Quic.OnStreamWrite.RISCV64
