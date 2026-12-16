import Expected.QuicRefLostARM64StreamEnv
import Proofs.QuicRefLostLossData
import Proofs.QuicRefLostARM64Pass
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


theorem StreamStart.handoff (h : StreamStart a s) (e : Loaded l a)
    (env : FindEnv a d) (y : StreamEnv a z) (kind : route (tag a) = .lookup 0) (live : answer a ≠ 0) :
    Handoff z a.input (packet a) (bytes s.mem) (answer a) y.loan := by
  have bound := bound_calls e d
  have x := h.transfer e kind live
  have align : (buffers a).sp.toNat % 16 = os.profile.stack := by
    cases os <;> exact e.stackAligned
  refine ⟨x,e.geometry,x.valid e.geometry bound y.code align,?_⟩
  have im : readsImage s.mem.read8 (buffers a).entry (image os.profile) := by
    let p := buffers a
    intro i hi
    rw [h.writes.outside _ (e.geometry.protect_code (address_inside _ e.geometry.codeValid hi))]
    exact env.wrapper i hi
  apply bound.lossLoaded e.geometry im
  · exact Quic.StreamAdvance.ARM64.bytes_address s.mem
  · exact (y.installed s.mem h.stack.outside h.stack.executable).1

end Quic.RefLost.ARM64
