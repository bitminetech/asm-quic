import Proofs.QuicConnTellPromote
import Expected.QuicConnTellARM64AllCalls
import Proofs.QuicConnTellARM64Loop
import Proofs.QuicConnTellARM64WriteNotice
import Proofs.QuicConnTellARM64Decisions

namespace Quic.ConnTell.ARM64
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


variable {z : VisitLinks os.profile} {t : Arm64.State} {es : List (Observation (walkChildren a z).Log)}

def Images.notices (h : Images a z) : NoticeImages a :=
  ⟨h.room,h.action,h.handle,h.copy⟩

theorem includeWalk (run : Route engine os.profile a.b (walkChildren a z) es s t) :
    Route engine os.profile a.b (allCalls a z) (injectLog fromWalk es) s t := by
  apply run.promote
  intro k u v ran
  cases k
  case streamAt | streamTell => exact ⟨fun _ _ => Iff.rfl,fun _ _ _ h => h⟩
  all_goals exact False.elim ran

theorem chargeWalk (es : WalkLog) :
    cost weight (injectLog fromWalk es) = cost walkWeight es := by
  rw [costInject]
  rfl

theorem connectingLength (b : Buffers) (q : Request) (c : Cursor) :
    (connectingLog b q c).length ≤ 16 := by
  unfold connectingLog
  (repeat' split) <;> simp [wantLog,knownLog,phaseLog]

theorem walkingLength (b : Buffers) (q : Request) (c : Cursor) :
    (walkingLog b q c).length ≤ 12 := by
  unfold walkingLog
  (repeat' split) <;> simp [eligibleLog,activeLog]

theorem endingLength (b : Buffers) (q : Request) (c : Cursor) :
    (endingLog b q c).length ≤ 20 := by
  unfold endingLog
  (repeat' split) <;> simp [pendingGoneLog,earlyLog,visibleLog,inboundLog]

end Quic.ConnTell.ARM64
