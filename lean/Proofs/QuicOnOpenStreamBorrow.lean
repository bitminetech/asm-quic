import Proofs.QuicOnOpenStreamRequest

namespace Quic.OnOpenStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (submem subinside)

variable {p : Profile} {b : Buffers} {v : Address} {n : Nat}

def adapt {p q : StreamNew.Registered.Buffers} {m : Bytes}
    (eq : p = q) (r : StreamNew.Registered.Resources m q) :
    StreamNew.Registered.Resources m p := eq.symm ▸ r

theorem adapt_layout {p q : StreamNew.Registered.Buffers} {m : Bytes}
    (eq : p = q) (r : StreamNew.Registered.Resources m q) :
    (adapt eq r).layout = r.layout := by cases eq; rfl

theorem new_live {r} (h : r ∈ (b.newBuffers p).images p) : r ∈ b.images p :=
  List.mem_append_right _ h

theorem Geometry.createRead (g : Geometry p b)
    (ok : inside (b.newBuffers p).stateRegion v n ∨ inside (b.newBuffers p).offsetRegion v n ∨
      inside ((b.newBuffers p).stackRead p) v n) :
    inside b.arena v n ∨ inside (b.stack p) v n := by
  rcases ok with ram|request|stack
  · exact .inl ram
  · exact .inr (inStack (subinside g.request.1 request))
  · exact .inr (inStack (subinside g.newStack stack))

theorem Geometry.createWrite (g : Geometry p b) :
    inside (b.scratch p) ((b.newBuffers p).stackBase p)
      (StreamNew.Registered.stackWritable p) := by
  have := g.newStack
  unfold inside at *
  omega

theorem Geometry.creationRet (g : Geometry p b) :
    (b.code p).Contains (b.newBuffers p).ret := by
  have := g.resumeInside .create
  cases p <;> exact this

end Quic.OnOpenStream.Registered
