import Proofs.QuicFrameStreamRISCV64Return

noncomputable section
namespace Quic.FrameStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def failLog (p : Buffers) : List Event :=
  [⟨p.entry + 196, 4, []⟩]


def abortLog (p : Buffers) := failLog p ++ exitLog p

def finishLog (p : Buffers) := publishLog p ++ exitLog p

theorem abortRun (e : Loaded load a) (bad : Short a load s) :
    ∃ t, Runs a (abortLog a.b) s t ∧ Done 2 a (original a) t := by
  obtain ⟨_,c,p⟩ := bad
  obtain ⟨step,atU⟩ := one_addi e p (by decide) (src := 0) (dst := 10)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 2 rfl
  let u := regStep load.actualEntry 196 s 10 2
  change At (a := a) load u 198 at atU
  have result : HasWord u 10 2 := word_set (validReg _ (by decide)) _
  have ep : Epilogue a (original a) u := ⟨c.frame.mem atU.frame rfl,c.view,c.spill,c.sp.regKeep (by decide)⟩
  have pc : u.regs.get? .PC = some (address (buffers a).entry 198) := by rw [e.entry]; exact atU.pc
  obtain ⟨t,path,d,eq⟩ := restore_exit e ep pc result
  refine ⟨t,?_,d⟩
  have head : Runs a (failLog a.b) s u := by
    simp only [observe,e.width] at step
    unfold failLog
    rw [e.located.entry]
    exact step
  exact head.append path

theorem finish (e : Loaded load a) {h : Header} {o : Owned a.input} (d : Resumed a h s)
    (ok : decoded a.input = some h) (answer : Answer o (bytes a s)) :
    ∃ t, Runs a (finishLog a.b) s t ∧ Done 0 a (bytes a t) t ∧ Published o (bytes a t) := by
  obtain ⟨u,run,c,p,result,words⟩ := publishResult e d ok answer
  have pc : u.regs.get? .PC = some (address (buffers a).entry 198) := by rw [e.entry]; exact p.pc
  obtain ⟨t,path,done,eq⟩ := restore_exit e c pc result
  rw [← eq] at words
  exact ⟨t,run.append path,by rw [eq]; exact done,words⟩

end Quic.FrameStream.RISCV64
