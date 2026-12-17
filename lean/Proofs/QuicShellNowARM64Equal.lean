import Proofs.QuicShellNowARM64Finish

namespace Quic.ShellNow.ARM64
open Quic.Baseline
open Quic.Winsock (plus reads)
open Quic.Winsock.ARM64 (observe words Executable reg Preserved ABI)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.Put24.Contract (Load)
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

variable {l : Load .windowsArm} {p : Key} {s t u : State} {es : List Event}


theorem verified : model.Verified := by
  intro l p s load
  have e : Loaded l p s := load
  obtain ⟨run₁,pc₁,ready₁,fr₁⟩ := counterPath e
  refine ⟨⟨e.geometry,e.geometry.safe,?_⟩,counterEntry s,run₁,pc₁,ready₁,
    fun r _ => possible _ e.geometry _ ready₁ r.ticks,?_⟩
  · change 9 + 1 + 5 + 1 + 16 ≤ 32
    decide
  intro r ok x first
  have h : Reply .counter p (counterEntry s) r.ticks x := first
  obtain ⟨run₂,pc₂,ready₂,fr₂⟩ := frequencyPath e h ready₁ (fr₁.trans (replyFrame h))
  refine ⟨frequencyEntry x,run₂,pc₂,ready₂,possible _ e.geometry _ ready₂ r.frequency,?_⟩
  intro v second
  have j : Reply .frequency p (frequencyEntry x) r.frequency v := second
  exact finish e ok h ready₁ j ready₂ (fr₂.trans (replyFrame j))

theorem windows_equal : Expected := verified.equal

end Quic.ShellNow.ARM64
