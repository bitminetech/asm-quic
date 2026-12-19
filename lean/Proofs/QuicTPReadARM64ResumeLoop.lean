import Proofs.QuicTPReadARM64Payload

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

variable {q : Pending} {rest : Wire}

theorem resumeLoop (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 1068 cur wire q)
    (next : reg s 26 = last)
    (remaining : Remaining a.b (bytes a.initial.mem) last rest) :
    ∃ t, Route engine os.profile a.b c ((resumeLoopLog a.b).map Observation.step) s t ∧
      LoopAt a t 92 last rest q := by
  let u := payloadOp4 s
  let v := payloadOp5 u
  have pc : u.pc = a.b.entry + 1072 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have jump : v.pc = a.b.entry + 92 := by
    change u.pc + (-980) = _
    rw [pc,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (resumeLoopLog a.b) s v :=
    (payloadOpStep4 e h.frame h.live h.pc).append (payloadOpStep5 (s := u) e h.frame h.live pc)
  exact ⟨v,.block path (resumeLoopScope e),h.frame,h.live,jump,h.sp,h.conn,next,
    h.stop,h.seen,h.ambient,h.mem.move remaining⟩

end Quic.TPRead.ARM64
