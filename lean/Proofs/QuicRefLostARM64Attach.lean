import Proofs.QuicRefLostARM64Permit
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}




variable {d : Children l} {z : LossLink d}


theorem StreamStart.attach (h : StreamStart a s) (e : Loaded l a)
    (env : FindEnv a d) (y : StreamEnv a z) (kind : route (tag a) = .lookup 0) (live : answer a ≠ 0) :
    let f := h.handoff e env y kind live
    ∃ c : StreamLoss.ARM64.Call (lossOS os), c.s = s ∧
      c.d.b = streamBuffers z (buffers a) (answer a) ∧
      c.d.output = f.data.output ∧ c.d.key = f.data.key := by
  intro f
  let b := streamBuffers z (buffers a) (answer a)
  have bound := bound_calls e d
  have entry : b.entry = childEntry (buffers a) .stream := destination bound _
  have back : b.ret = linkPC (buffers a) .stream := continuation_eq bound _
  have sp : s.sp = b.sp := h.sp.trans (child_sp _ os).symm
  have pc : s.pc = b.entry := h.pc.trans entry.symm
  have link : reg s 30 = b.ret := h.link.trans back.symm
  have perm := h.permission e y kind live
  cases os <;> exact ⟨⟨f.data,s,rfl,perm,pc,h.running,sp,h.ptr,h.request,link⟩,rfl,rfl,rfl,rfl⟩

end Quic.RefLost.ARM64
