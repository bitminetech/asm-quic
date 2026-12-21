import Proofs.QuicOnAckX86DetectCode

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {v : Address}
open Quic.StreamFree.Registered (readsImage)

theorem AtDetect.loaded (h : AtDetect a m slots v s) (e : Loaded l a)
    (code : DetectImage a)
    {b : DetectLoss.Machine.X86_64.Invocation os} (ctx : DetectContext a s b) :
    DetectLoss.Machine.X86_64.Loaded (a.calls (Call.detect.index os.profile)) b := by
  have g := e.geometry
  have geo := detectGeometry g code.installed
  have dest := Call.detect.target e.located
  have ret : resume a.b .detect = DetectLoss.Registered.continuation (a.calls (Call.detect.index os.profile)) := resume_eq e .detect
  have align := g.nested_aligned
  refine ⟨ctx.caller,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ctx.initial,← dest];exact h.pc
  · rw [ctx.initial];exact h.live
  · rw [ctx.storage,ctx.initial];exact h.incoming e
  · rw [ctx.storage,← ret];cases os <;> rfl
  · rw [ctx.initial];exact h.image e code
  · rw [ctx.storage];exact geo
  · rw [ctx.initial,h.sp];cases os <;> exact align
  · rw [ctx.initial];exact h.direction
  · rw [ctx.storage,ctx.executable];exact code.executable
  · rw [← ret]
    exact (e.executable _ (g.site (d := callOffset .detect+5) (by rw [size os];decide))).2
  · rw [ctx.storage,ctx.readable]
    intro v hit
    apply e.readable
    rcases hit with data|arg|st
    · exact .inl data
    · exact .inr (.inr (.inr (submem (Geometry.scratchStack _ _) (submem (detectArgsSpan g) arg))))
    exact .inr (.inr (.inr (submem (Geometry.scratchStack _ _) ((detectLoan g).mem st))))
  · rw [ctx.storage,ctx.writable]
    exact fun v hit => e.writable v (hit.imp_right fun st => submem (detectWriteSpan g) st)

end Quic.OnAck.X86_64
