import Proofs.QuicShellClockARM64Store

import Proofs.QuicShellClockMicros

namespace Quic.ShellTime.ARM64
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

open ClockProof (engine model)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


theorem timeGrants {l : Load .linuxArm} (e : Loaded .clock .linux l p s)
    (h : Active .linux p s u) :
    u.spAligned = true ∧ u.mem.canRead (u.sp+96) 8 = true ∧
    u.mem.canRead (u.sp+96+8) 8 = true ∧
    u.mem.canWrite (reg u 19+0) 8 = true ∧ u.mem.canWrite (reg u 19+8) 8 = true := by
  have g := e.geometry
  have first : inside (p.buffer .clock) p.arg 8 :=
    ⟨Nat.le_refl _,Nat.add_le_add_left (show 8 ≤ 48 by decide) _⟩
  have second : inside (p.buffer .clock) (p.arg+8) 8 :=
    inside_offset g.buffer (d := 8) (w := 8) (by change 8+8 ≤ 48;decide) (by decide)
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [h.sp]; exact alignedFrame g)
  · rw [h.sp];exact h.broad.readable _ _ (e.stackRead _ _ (g.room 96 8 (by decide) (by decide)))
  · rw [h.sp,BitVec.add_assoc]
    exact h.broad.readable _ _ (e.stackRead _ _ (g.room 104 8 (by decide) (by decide)))
  · simp only [h.arg,show p.arg + (0 : Word) = p.arg by simp]
    exact (MemoryFrame.writeable h.broad _ _).trans (e.contextWrite rfl _ _ first)
  · rw [h.arg]
    exact (MemoryFrame.writeable h.broad _ _).trans (e.contextWrite rfl _ _ second)

end Quic.ShellTime.ARM64
