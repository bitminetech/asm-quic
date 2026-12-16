import Proofs.QuicRefLostX86Permit
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {z : LossLink d}


theorem StreamStart.attach (h : StreamStart a s) (e : Loaded l a)
    (y : StreamEnv a z) (kind : route (tag a) = .lookup 0) (live : answer a ≠ 0) :
    let f := h.handoff e y kind live
    ∃ c : StreamLoss.X86_64.Call (lossOS os), c.s = s ∧
      c.d.b = streamBuffers z (buffers a) (answer a) ∧
      c.d.output = f.data.output ∧ c.d.key = f.data.key := by
  intro f
  let b := streamBuffers z (buffers a) (answer a)
  have bound := bound_calls e d
  have entry : b.entry = childEntry (buffers a) .stream := destination bound _
  have back : b.ret = linkPC (buffers a) .stream := continuation_eq bound _
  have sp : s.regs.rsp = b.sp := h.sp.trans (child_sp _ os).symm
  have pc : s.rip = b.entry := h.pc.trans entry.symm
  have link : s.mem.readSize .q b.sp = b.ret := by rw [← sp,back];exact h.link
  have dir := (congrArg Prod.fst h.fixed.1).trans e.directionClear
  have img := (y.installed s.mem h.stack).2
  have canon := h.canonical_child e y kind live
  have ret : canonical b.ret = true := by rw [back];exact canonical_code e 269 (by decide)
  cases os <;> exact ⟨⟨f.data,s,rfl,⟨img.1,img.2⟩,pc,h.running,sp,h.ptr,h.request,link,dir,canon,ret⟩,
    rfl,rfl,rfl,rfl⟩

end Quic.RefLost.X86_64
