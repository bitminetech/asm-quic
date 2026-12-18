import Proofs.QuicFrameCloseRISCV64Return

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


variable {m : Bytes}

def afterDrainLog (p : Buffers) : List Event :=
  [⟨p.entry + 86, 2, []⟩]

theorem afterDrain (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 86))
    (ok : HasWord s 10 (0)) :
    ∃ t, Runs a (afterDrainLog (buffers a) ++ exitLog (buffers a)) s t ∧
      Done 0 a m t ∧ (bytes a t) = (bytes a s) := by
  have p := c.atPC e (off := 86) pc
  let u := jumpStep load.actualEntry 86 s (address load.actualEntry 90)
  obtain ⟨step,next⟩ := one_jal e p (by decide) (dest := 90) 4 rfl (pc_relative _ _ rfl) (by decide)
  have pc' : u.regs.get? .PC = some (address (buffers a).entry 90) := by
    rw [e.entry]
    exact next.pc
  have held : Control a m u := ⟨c.frame.mem next.frame rfl,c.view,c.spill,
    jump_keeps c.sp (by decide) (by decide),jump_keeps c.state (by decide) (by decide),jump_keeps c.now (by decide) (by decide),jump_keeps c.request (by decide) (by decide)⟩
  have ret : HasWord u 10 0 := jump_keeps ok (by decide) (by decide)
  have first : Runs a (afterDrainLog (buffers a)) s u := by
    unfold afterDrainLog
    rw [e.entry]
    simp only [observe,e.width] at step
    exact step
  obtain ⟨t,run,done,same⟩ := restore_exit e held pc' ret
  exact ⟨t,first.append run,done,same⟩

def tooLongLog (p : Buffers) : List Event :=
  [⟨p.entry + 88, 4, []⟩]

theorem tooLong (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 88)) :
    ∃ t, Runs a (tooLongLog (buffers a) ++ exitLog (buffers a)) s t ∧
      Done 2 a m t ∧ (bytes a t) = (bytes a s) := by
  have p := c.atPC e (off := 88) pc
  let u := regStep load.actualEntry 88 s 10 2
  obtain ⟨step,next⟩ := one_addi e p (by decide) (src := 0) (dst := 10)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 2 rfl
  have pc' : u.regs.get? .PC = some (address (buffers a).entry 90) := by
    rw [e.entry]
    exact next.pc
  have held : Control a m u := ⟨c.frame.mem next.frame rfl,c.view,c.spill,
    (c.sp.regKeep (by decide)),(c.state.regKeep (by decide)),(c.now.regKeep (by decide)),(c.request.regKeep (by decide))⟩
  have ret : HasWord u 10 2 := word_set (validReg _ (by decide)) _
  have first : Runs a (tooLongLog (buffers a)) s u := by
    unfold tooLongLog
    rw [e.entry]
    simp only [observe,e.width] at step
    exact step
  obtain ⟨t,run,done,same⟩ := restore_exit e held pc' ret
  exact ⟨t,first.append run,done,same⟩


end Quic.FrameClose.RISCV64
