import Proofs.QuicRefAckedARM64Loaded
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}




variable {d : Children l} {links : StreamAcked.Registered.Children (d.load .stream)}
variable {i : StreamAcked.Registered.Input (bytes s.mem) (streamArgs a d s)}
variable {eng : StreamAcked.Registered.Engines links (streamArgs a d s)}


theorem StreamStart.ready (h : StreamStart a s) (e : Loaded l a) (z : FindEnv a d)
    (env : StreamEnv a d links) (kind : tag a = 2) (live : answer a ≠ 0)
    (i : StreamAcked.Registered.Input (bytes s.mem) (streamArgs a d s)) :
    ∃ z : StreamAcked.ARM64.Deployment (d.load .stream) (streamInvoke a d s i),
      z.children = links ∧ StreamAcked.ARM64.Ready (d.load .stream) (streamInvoke a d s i) z := by
  obtain ⟨eng,⟨recov⟩,im⟩ := h.images e env kind live
  have entry := h.loaded (i := i) e z env im
  have r := im.insert
  have m := im.move
  have f := im.loss
  exact ⟨⟨links,eng,recov⟩,rfl,entry,
    ⟨r.valid,r.state,r.stack,r.separate,r.child,r.wrapper⟩,
    ⟨m.body,m.heap,m.remove⟩,⟨f.image,f.body⟩⟩

end Quic.RefAcked.ARM64
