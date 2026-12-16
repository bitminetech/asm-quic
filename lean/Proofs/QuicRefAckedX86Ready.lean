import Proofs.QuicRefAckedX86Loaded
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {links : StreamAcked.Registered.Children (d.load .stream)}
variable {i : StreamAcked.Registered.Input (bytes s.mem) (streamArgs a d s)}
variable {eng : StreamAcked.Registered.Engines links (streamArgs a d s)}


theorem StreamStart.ready (h : StreamStart a s) (e : Loaded l a)
    (env : StreamEnv a d links) (kind : tag a = 2) (live : answer a ≠ 0)
    (i : StreamAcked.Registered.Input (bytes s.mem) (streamArgs a d s)) :
    ∃ z : StreamAcked.X86_64.Deployment (d.load .stream) (streamInvoke a d s i),
      z.children = links ∧ StreamAcked.X86_64.Ready (d.load .stream) (streamInvoke a d s i) z := by
  obtain ⟨eng,⟨recov⟩,im⟩ := h.images e env kind live
  have entry := h.loaded (i := i) e env im
  have r := im.insert
  have m := im.move
  have f := im.loss
  exact ⟨⟨links,eng,recov⟩,rfl,entry,
    ⟨r.valid,r.state,r.stack,r.separate,r.child,r.executable⟩,
    ⟨m.body,m.heap,m.remove,m.executable⟩,⟨f.image,f.body,f.executable⟩⟩

end Quic.RefAcked.X86_64
