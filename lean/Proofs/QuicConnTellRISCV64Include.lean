import Proofs.QuicConnTellPromote
import Expected.QuicConnTellRISCV64AllCalls
import Proofs.QuicConnTellRISCV64Loop
import Proofs.QuicConnTellRISCV64WriteNotice
import Proofs.QuicConnTellRISCV64Decisions

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


variable {z : VisitLinks .linuxRV} {t : RAMMachine} {es : List (Observation (walkChildren a z).Log)}

def Images.notices (h : Images a z) : NoticeImages a :=
  ⟨h.room,h.action,h.handle,h.copy⟩

theorem includeWalk (run : Route engine .linuxRV a.b (walkChildren a z) es s t) :
    Route engine .linuxRV a.b (allCalls a z) (injectLog fromWalk es) s t := by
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

end Quic.ConnTell.RISCV64
