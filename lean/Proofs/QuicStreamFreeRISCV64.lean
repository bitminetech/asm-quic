import Proofs.QuicStreamFreeRISCV64Simulate
import Proofs.QuicStreamFreeRISCV64Engine

namespace Quic.StreamFree.RISCV64

open Quic.StreamFree.Registered

noncomputable def refinement : Refinement machine where
  atPhase := atPhase
  trace := trace
  deterministic := deterministic
  geometry := fun e => e.geometry
  initial := fun _ => ⟨rfl, rfl⟩
  segment := by
    intro load a ph m op next out s e step here
    change Loaded load a at e
    obtain ⟨t, ran, after⟩ := simulate e step here
    have bound := segment_bounds e.geometry (sizes (buffers a)) (stackMod e) a.input step
    exact ⟨t, ran, after, bound.1, bound.2⟩
  returned := by
    intro load a out r e done
    change Loaded load a at e
    change Done a out r at done
    exact ⟨done.pc, done.status, by rw [← e.caller]; exact done.abi,
      done.view, done.frame.2⟩

theorem linux_equal : LinuxExpected := refinement.equal

end Quic.StreamFree.RISCV64
