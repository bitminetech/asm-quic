import Proofs.QuicStreamAckedLossInside
import Proofs.QuicStreamAckedX86LossData
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {recov : Recovery d (buffers a) (lossOffset a)} {c : StreamLoss.Registered.Data os.profile}

theorem Retrying.childImage (h : Retrying a s r) (e : Loaded l a) (ins : InsertEnv a d) :
    RangesAdd.X86_64.HasImage (lossBuffers a).target s.mem := by
  have dst : (lossBuffers a).target = (d.load (addSite false)).actualEntry :=
    ((bound_calls e d).dest .insert).symm
  rw [dst]
  let b := false
  intro i hi
  unfold RangesAdd.X86_64.address
  rw [h.writes _ (ins.protected b (address_inside _ (ins.valid b) hi))]
  exact ins.child b _ hi

theorem Retrying.bodyImage (h : Retrying a s r) (recov : Recovery d (buffers a) (lossOffset a))
    (env : LossEnv a d) : StreamLoss.X86_64.Image (lossBuffers a).entry s.mem := by
  have code : protectedCode (buffers a) os.profile ((lossBuffers a).code os.profile) := recov.images.1
  intro i hi
  have fit : i < ((lossBuffers a).code os.profile).size := by cases os <;> exact hi
  unfold StreamLoss.X86_64.addr
  exact (h.writes _ (text_at code i fit)).trans (env.body i hi)

end Quic.StreamAcked.X86_64
