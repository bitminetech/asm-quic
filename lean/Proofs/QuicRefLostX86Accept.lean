import Expected.QuicRefLostX86StreamEnv
import Proofs.QuicRefLostLossData
import Proofs.QuicRefLostX86Pass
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


theorem StreamStart.handoff (h : StreamStart a s) (e : Loaded l a)
    (y : StreamEnv a z) (kind : route (tag a) = .lookup 0) (live : answer a ≠ 0) :
    Handoff z a.input (packet a) (bytes s.mem) (answer a) y.loan := by
  have bound := bound_calls e d
  have x := h.transfer e kind live
  have align : (buffers a).sp.toNat % 16 = os.profile.stack := by
    cases os <;> exact e.stackAligned
  refine ⟨x,e.geometry,x.valid e.geometry bound y.code align,?_⟩
  have im : readsImage s.mem.read (buffers a).entry (image os.profile) := by
    let p := buffers a
    apply h.writes.image
    · have same : image os.profile = x86Image := by cases os <;> rfl
      rw [same]
      simpa only [buffers,e.caller] using e.wrapperImage
    intro i hi
    exact e.geometry.protect_code (address_inside _ e.geometry.codeValid hi)
  apply bound.lossLoaded e.geometry im
  · exact Quic.StreamAdvance.X86_64.bytes_address s.mem
  · exact (y.installed s.mem h.stack).1

end Quic.RefLost.X86_64
