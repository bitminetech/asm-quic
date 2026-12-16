import Expected.QuicHandshakeCompleteARM64DiscardEnv
import Proofs.QuicHandshakeCompleteARM64DiscardAdmit
import Proofs.QuicDiscardSpaceARM64Dispatch

namespace Quic.HandshakeComplete.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : State}

variable {p : DiscardPlacement d}

theorem DiscardArgs.mappingEq (h : DiscardArgs a s) (e : Loaded l a) (i : ActualInput a d s) :
    SameMapping a d (discardCall a d s i) :=
  ⟨h.layout e d,h.writes.perm,h.writes.readable,fun v st sp => h.writes.outside v (fun hit => hit.elim st sp)⟩

theorem DiscardArgs.ready (h : DiscardArgs a s) (e : Loaded l a)
    (env : DiscardEnv a p) (i : ActualInput a d s) :
    ∃ z : DiscardSpace.Machine.ARM64.Deployment (d.load .discard) (discardCall a d s i),
      z.calls = p.calls ∧ DiscardSpace.Machine.ARM64.Ready (d.load .discard) (discardCall a d s i) z := by
  have im := env.images _ (h.mappingEq e i)
  exact ⟨⟨p.calls,p.timer⟩,rfl,h.loaded e env.code i,im.space,im.records,im.free,im.timer⟩

theorem DiscardArgs.run (h : DiscardArgs a s) (e : Loaded l a)
    (env : DiscardEnv a p) (i : ActualInput a d s) :
    ∃ (z : DiscardSpace.Machine.ARM64.Deployment (d.load .discard) (discardCall a d s i)), ∃ log t,
      DiscardSpace.Machine.ARM64.Ready (d.load .discard) (discardCall a d s i) z ∧
      DiscardSpace.Machine.ARM64.Completed (discardCall a d s i) z log t ∧
      DiscardRun a p s log t ∧ (∀ u, discardRaw a p s u → t = u) := by
  obtain ⟨z,link,ready⟩ := h.ready e env i
  obtain ⟨log,t,done⟩ := DiscardSpace.Machine.ARM64.total ready
  have m := h.mappingEq e i
  obtain ⟨run,stop⟩ := done.firstReturn ready.loaded
  rw [m.buffersEq,link] at run stop
  exact ⟨z,log,t,ready,done,⟨run,_,z,rfl,m,link,ready,done.path⟩,stop⟩

end Quic.HandshakeComplete.Machine.ARM64
