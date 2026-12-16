import Proofs.QuicStreamAckedX86Call
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

theorem argsSafe (g : Geometry os.profile p) :
    ∀ ev ∈ argsTrace p, allowed os.profile p ev := by
  intro ev mem
  simp only [argsTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · apply siteBound g 69 3 (by decide) (by decide); simp
  · apply siteBound g 72 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    apply Or.inr
    simpa [slot] using frameScope g 0 8 (by decide) (by decide)
  · apply siteBound g 76 5 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 8 8 (by decide) (by decide))
  · apply siteBound g 81 9 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 16 8 (by decide) (by decide))
  · apply siteBound g 90 3 (by decide) (by decide); simp

theorem child_sp (p : Buffers) (os : OS) :
    p.childSP os.profile = frame p - 8 := by cases os <;> rfl

theorem child_scope (g : Geometry os.profile p) :
    inside (p.stackWrite os.profile) (frame p - 8) 8 := by
  have fit := g.child_area
  rw [child_sp,show os.profile.stack = 8 by cases os <;> rfl] at fit
  exact fit

theorem callSafe (g : Geometry os.profile p) (k : Site) :
    allowed os.profile p (callEvent p k) := by
  cases k
  · apply siteBound g 93 5 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (child_scope g)
  · apply siteBound g 151 5 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (child_scope g)
  · apply siteBound g 166 5 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (child_scope g)
  · apply siteBound g 188 5 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (child_scope g)
  · apply siteBound g 205 5 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (child_scope g)

theorem bound_calls (e : Loaded l a) (d : Children l) : Bound d (buffers a) :=
  ⟨e.incoming.1,by simp only [buffers,e.caller],e.geometry.codeValid⟩

end Quic.StreamAcked.X86_64
