import Proofs.QuicStreamAckedLossInside
import Proofs.QuicStreamAckedARM64LossData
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

theorem Retrying.childImage (h : Retrying a s r) (e : Loaded l a) (ins : InsertEnv a d) :
    RangesAdd.ARM64.HasImage (lossBuffers a).target s.mem := by
  have dst : (lossBuffers a).target = (d.load (addSite false)).actualEntry :=
    ((bound_calls e d).dest .insert).symm
  rw [dst]
  let b := false
  intro i
  obtain ⟨aligned,executable,fetched⟩ := ins.child b i
  refine ⟨aligned,(h.writes.executable _ _).trans executable,?_⟩
  rw [← fetched,h.writes.read32]
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply ins.protected b
  apply address_inside _ (ins.valid b)
  have lim := i.isLt
  have width : RangesAdd.ARM64.image.length = 4 * RangesAdd.ARM64.words.length := by decide +kernel
  change _ < RangesAdd.ARM64.image.length
  rw [width]
  omega

theorem Retrying.bodyImage (h : Retrying a s r) (recov : Recovery d (buffers a) (lossOffset a))
    (env : LossEnv a d) : StreamLoss.ARM64.HasImage (lossBuffers a).entry s.mem := by
  have code : protectedCode (buffers a) os.profile ((lossBuffers a).code os.profile) := recov.images.1
  intro i
  obtain ⟨aligned,executable,fetched⟩ := env.body i
  refine ⟨aligned,(h.writes.executable _ _).trans executable,?_⟩
  rw [← fetched,h.writes.read32]
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have size : (StreamLost.Linked.text os.profile).length = 4 * StreamLoss.ARM64.words.length := by
    cases os <;> decide +kernel
  apply text_at code
  change _ < (StreamLost.Linked.text os.profile).length
  rw [size]
  have := i.isLt
  omega

end Quic.StreamAcked.ARM64
