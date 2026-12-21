import Proofs.QuicOnAckARM64TidyMemory
import Expected.QuicOnAckARM64TidyEnv

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.TPWrite.ARM64 (read_word)
open Arm64
open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat} {slots : List (Nat × Address)} {t : Arm64.State}

variable {q : Request} {k : SpaceID} {w : Bytes} {z : Evidence}

theorem executeTidy (e : Loaded l a) (env : TidyEnv a)
    (prior : Sweep a q k m w z s 760)
    (h : TidyStart a r n w (localSlots a q k m z) (invoke a.b .tidy s)) :
    let es := tidyTrace a.b r n w os.profile
    ∃ t, tidyReturn (a.b.child .tidy) (resume a.b .tidy) es (invoke a.b .tidy s) t ∧
      es.length ≤ 13*n + 15 ∧
      Sweep a q k m (trimmedState a.b r n w) z t 764 := by
  intro es
  let c := invoke a.b .tidy s
  have act := prior.active
  have grant := h.executionEntry e env
  obtain ⟨events,t,fetched,pc,running,_,data,sp,keep,vec,_,bound,_,_,trace⟩ :=
    Quic.RingTidy.ARM64.trace_execution _ _ grant
  obtain ⟨fr,bank⟩ := h.stored e data
  have dest := pc.trans h.link
  have same : events = es := trace.trans (h.trace e)
  rw [same] at fetched bound
  rw [(h.dimensions e).2.2] at bound

  refine ⟨t,⟨fetched,dest,fun v hit => tidyFirst e env v hit⟩,by omega,
    ⟨⟨fr,dest,sp.trans act.sp,?_,?_,?_,?_,?_,?_,running,vec.trans act.vectors,?_⟩,bank,?_,?_⟩⟩
  · exact (keep 27 (by decide)).trans act.arena
  · exact (keep 21 (by decide)).trans act.ranges
  · exact (keep 20 (by decide)).trans act.space
  · exact (keep 22 (by decide)).trans act.count
  · exact (keep 23 (by decide)).trans act.delay
  · exact (keep 19 (by decide)).trans act.connection
  · exact (keep 18 (by decide)).trans act.platform
  · exact (keep 25 (by decide)).trans prior.batch
  · exact (keep 26 (by decide)).trans prior.selected

end Quic.OnAck.ARM64
