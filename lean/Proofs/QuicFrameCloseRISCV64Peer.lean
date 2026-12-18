import Proofs.QuicFrameCloseRISCV64Choose

noncomputable section
namespace Quic.FrameClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


def shiftLog (p : Buffers) : List Event :=
  [⟨p.entry + 80, 4, []⟩]

theorem shift (e : Loaded load a) (c : Control a (marked a.b (original a)) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 80))
    (state : HasWord s 10 (a.b.state))
    (now : HasWord s 11 (a.b.now)) :
    ∃ t, Runs a (shiftLog (buffers a)) s t ∧ Control a (marked a.b (original a)) t ∧
      bytes a t = bytes a s ∧ t.regs.get? .PC = some (address (buffers a).entry 82) ∧
      HasWord t 10 (a.b.state) ∧
      HasWord t 11 (a.b.now) ∧
      HasWord t 12 (frameBase a.b + 120) := by
  have p := c.atPC e (off := 80) pc
  let t := regStep load.actualEntry 80 s 12 (frameBase a.b + 120)
  obtain ⟨step,next⟩ := one_addi e p (by decide) (src := 2) (dst := 12)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ c.sp 120 rfl
  refine ⟨t,?_,⟨c.frame.mem next.frame rfl,c.view,c.spill,
    (c.sp.regKeep (by decide)),(c.state.regKeep (by decide)),(c.now.regKeep (by decide)),(c.request.regKeep (by decide))⟩,rfl,?_,
    (state.regKeep (by decide)),(now.regKeep (by decide)),word_set (validReg _ (by decide)) _⟩
  · unfold shiftLog
    rw [e.entry]
    simp only [observe,e.width] at step
    exact step
  · rw [e.entry]
    exact next.pc

def peerLog (b : Buffers) := chooseLog b ++ if b.app then shiftLog b else []

theorem peer (e : Loaded load a) (c : Control a (marked a.b (original a)) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 64)) :
    ∃ t, Runs a (peerLog (buffers a)) s t ∧ Control a (marked a.b (original a)) t ∧
      (bytes a t) = (bytes a s) ∧ t.regs.get? .PC = some (address (buffers a).entry 82) ∧
      HasWord t 10 (a.b.state) ∧
      HasWord t 11 (a.b.now) ∧
      HasWord t 12 (a.b.peer .linuxRV) := by
  obtain ⟨u,run,held,same,dest,state,now,ptr⟩ := choose e c pc
  have out : a.b.output .linuxRV = frameBase a.b + 112 := by
    unfold Buffers.output
    rw [← frame_eq a.b]
    rfl
  cases app : a.b.app with
  | false =>
    have eq : a.b.peer .linuxRV = frameBase a.b + 112 := by
      unfold Buffers.peer
      simp [app,out]
    simp only [app] at dest
    refine ⟨u,?_,held,same,dest,state,now,?_⟩
    · simpa [peerLog,buffers,app] using run
    · rw [eq];exact ptr
  | true =>
    have eq : a.b.peer .linuxRV = frameBase a.b + 120 := by
      unfold Buffers.peer
      simp [app,out,BitVec.add_assoc]
    simp only [app] at dest
    obtain ⟨v,step,held',same',done,x,y,z⟩ := shift e held dest state now
    refine ⟨v,?_,held',same'.trans same,done,x,y,?_⟩
    · simpa [peerLog,buffers,app] using run.append step
    · rw [eq];exact z

end Quic.FrameClose.RISCV64
