import Proofs.QuicStreamAckedARM64Moved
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

variable {b : Bool} {eng : Engines d (buffers a)}

theorem Moving.invoke (h : Moving a b s r) (e : Loaded l a)
    (ins : InsertEnv a d) (env : MoveEnv a eng)
    (v : View (buffers a) (arena a s) (phase (bytes a.initial.mem) (buffers a)).1) :
    ∃ i es t, MoveRun a eng b s i es t ∧ visibleMotion (publicKey a.input) os b es ∧
      Advanced a.input (arena a t) ∧ Moved a b t r := by
  obtain ⟨i,ci⟩ := (h.transfer e eng v).input
  have ready := h.ready e ins env i
  obtain ⟨es,t,done,mem⟩ := StreamAdvance.ARM64.totalWithMemory ready
  obtain ⟨run,trace,result⟩ := h.motion e ci ready done
  exact ⟨i,es,t,run,trace,result,h.back e done (h.keep e done mem)⟩

end Quic.StreamAcked.ARM64
