import Proofs.QuicStreamAckedARM64Call
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

theorem argsSafe (g : Geometry os.profile p) :
    ∀ ev ∈ argsTrace p, allowed os.profile p ev := by
  intro ev mem
  simp only [argsTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · apply siteBound g 80 (by decide); simp
  · apply siteBound g 84 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 64 16 (by decide) (by decide))
  · apply siteBound g 88 (by decide); simp
  · apply siteBound g 92 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 80 8 (by decide) (by decide))
  · apply siteBound g 96 (by decide); simp

theorem child_sp (p : Buffers) (os : OS) :
    p.childSP os.profile = frame p := by cases os <;> exact BitVec.sub_zero _

theorem callSafe (g : Geometry os.profile p) (k : Site) :
    allowed os.profile p (callEvent p k) := by
  cases k
  · apply siteBound g 100 (by decide) ; simp
  · apply siteBound g 176 (by decide) ; simp
  · apply siteBound g 188 (by decide) ; simp
  · apply siteBound g 208 (by decide) ; simp
  · apply siteBound g 224 (by decide) ; simp

theorem bound_calls (e : Loaded l a) (d : Children l) : Bound d (buffers a) :=
  ⟨e.incoming.1,by simp only [buffers,e.caller],e.geometry.codeValid⟩

end Quic.StreamAcked.ARM64
