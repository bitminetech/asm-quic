import Expected.QuicStreamAckedARM64LossEnv
import Proofs.QuicStreamAckedRetried
import Proofs.QuicStreamAckedARM64LossLaunch
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {recov : Recovery d (buffers a) (lossOffset a)} {c : StreamLoss.Registered.Data os.profile}

theorem Retrying.loss_image (h : Retrying a s r) (recov : Recovery d (buffers a) (lossOffset a))
    (env : LossEnv a d) :
    StreamLoss.Registered.Holds (bytes s.mem) ((lossBuffers a).code os.profile)
      (StreamLost.Linked.text os.profile) := by
  refine ⟨env.image.1,?_⟩
  intro i hi
  let code := (lossBuffers a).code os.profile
  have protectedCode : Registered.protectedCode (buffers a) os.profile code := recov.images.1
  have fit : i < code.size := hi
  have eq : (code.base + BitVec.ofNat 64 i).toNat = code.base.toNat+i :=
    offset_nat protectedCode.1 fit (by decide : 0 < 1)
  apply Eq.trans _ (env.image.2 i hi)
  change bytes s.mem (code.base.toNat+i) = bytes a.initial.mem (code.base.toNat+i)
  rw [← eq,bytes_address,bytes_address,h.writes.outside _ (text_at protectedCode i fit)]

theorem Retrying.data (h : Retrying a s r) (e : Loaded l a) (recov : Recovery d (buffers a) (lossOffset a))
    (ins : InsertEnv a d) (env : LossEnv a d) (out : Advanced a.input (arena a s))
    (omitted : (phase (bytes a.initial.mem) (buffers a)).2 = some r) :
    ∃ c, LossData a.input recov (bytes s.mem) r c := by
  have align : (buffers a).sp.toNat % 16 = os.profile.stack := by
    cases os <;> exact e.stackAligned
  have args : StreamLost.requestAt (bytes s.mem) ((buffers a).arg os.profile).toNat = retransmit r := by
    obtain ⟨x,y,z⟩ := h.packet.words e.geometry
    rw [StreamLost.requestAt,x,y,z]
    rfl
  exact recov.admitted a.input e.geometry align (bound_calls e d)
    (wrapper_bytes e ins h.writes) (h.loss_image recov env) args out omitted

end Quic.StreamAcked.ARM64
