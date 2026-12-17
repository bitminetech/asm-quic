import Proofs.QuicConnFreeARM64Simulate
import Proofs.QuicConnFreeARM64Engine

namespace Quic.ConnFree.ARM64

open Quic.ConnFree.Registered

noncomputable def refinement (os : OS) : Refinement (machine os) where
  atPhase := atPhase
  trace := trace
  deterministic := deterministic
  geometry := fun e => e.geometry
  initial := fun _ => ⟨rfl, rfl⟩
  segment := by
    intro load a ph m op next out s e step here
    change Loaded load a at e
    obtain ⟨t, ran, after, nested⟩ := simulate e step here
    have bound := segment_bounds e.geometry (sizes os (buffers a)) (stackMod e) a.input step nested
    exact ⟨t, ran, after, bound.1, bound.2⟩
  returned := by
    intro load a out r e done
    change Loaded load a at e
    change Done a out r at done
    exact ⟨congrArg some done.pc, done.status, by rw [← e.caller]; exact done.abi,
      done.view, done.frame.outside⟩

theorem linux_equal : LinuxExpected := (refinement .linux).equal
theorem windows_equal : WindowsExpected := (refinement .windows).equal
theorem macos_equal : MacosExpected := (refinement .macos).equal

end Quic.ConnFree.ARM64
