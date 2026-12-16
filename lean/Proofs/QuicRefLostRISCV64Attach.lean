import Proofs.QuicRefLostRISCV64Permit
import Proofs.QuicRefLostGeometry

noncomputable section
namespace Quic.RefLost.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




variable {d : Children l} {z : LossLink d}


theorem StreamStart.attach (h : StreamStart a s) (e : Loaded l a)
    (y : StreamEnv a z) (kind : route (tag a) = .lookup 0) (live : answer a ≠ 0) :
    let f := h.handoff e y kind live
    ∃ c : StreamLoss.RVBody.Call, c.g.s = s ∧
      c.g.d.b = streamBuffers z (buffers a) (answer a) ∧
      c.g.physical = a.physical ∧ c.g.footprint = a.footprint ∧
      c.g.d.output = f.data.output ∧ c.g.d.key = f.data.key := by
  intro f
  let b := streamBuffers z (buffers a) (answer a)
  have bound := bound_calls e d
  have entry : b.entry = childEntry (buffers a) .stream := destination bound _
  have back : b.ret = linkPC (buffers a) .stream := continuation_eq bound _
  let g : StreamLoss.RVBody.Guest := ⟨f.data,s,a.physical,a.footprint⟩
  have fixed := loss_stable (g := g) h.fixed rfl
  have perm := y.mapped (answer a) (f.transfer.slot_inside e.geometry) f.valid.aligned.1
  have sp : b.sp = frame (buffers a) := BitVec.sub_zero _
  have ok : StreamLoss.RVBody.Loaded g := by
    refine ⟨?_,?_,?_,h.ptr,h.request,h.loss_regs e,rfl,perm.code,?_,?_,?_,?_,perm.listValid,perm.listLinear,
      ?_,?_,perm.writeInjective,perm.writeLinear,perm.writesApart,?_,?_⟩
    · change s.regs.get? .PC = some b.entry
      rw [entry];exact h.pc
    · change s.regs.get? .x1 = some b.ret
      rw [back];exact h.link
    · change s.regs.get? .x2 = some b.sp
      rw [sp];exact h.sp
    · exact fun t ok => perm.live t (fixed t ok)
    · exact fun t ok => perm.translation t (fixed t ok)
    · exact fun t ok => perm.wrapperFetch t (fixed t ok)
    · exact fun t ok => perm.childFetch t (fixed t ok)
    · exact fun t ok => perm.listCount t (fixed t ok)
    · exact fun t ok => perm.listWords t (fixed t ok)
    · exact fun t ok => perm.loads t (fixed t ok)
    · exact fun t ok => perm.stores t (fixed t ok)
  exact ⟨⟨g,ok⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Quic.RefLost.RISCV64
