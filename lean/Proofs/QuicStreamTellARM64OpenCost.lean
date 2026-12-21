import Proofs.QuicStreamTellCostFive
import Proofs.QuicStreamTellARM64OpenRun

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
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

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {kind : Address} {count n : Nat}

variable {inner : Load os.profile} {mode : OpenMode}

theorem Published.bound {rest : Children Arm64.State} {rs : RoomLog} {xs : StreamLog}
    {ys : ConnHandleLog} {t : Arm64.State}
    (pub : Published a inner rest mode rs xs ys t) (weight : rest.Log → Nat) :
    cost (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length weight))))
      (openLog a inner rest mode (readState a.b (bytes a.initial.mem) a.queue).count rs xs ys) ≤ 160 := by
  have h1 : (openingLog os.profile a.b mode).length ≤ 40 := by
    cases mode <;> cases os <;> simp [openingLog,initLog,prepareLog,assignedLog,peerLog]
  have h2 := decisionCost a .opened (actionChildren a (bothChildren a inner rest)) rs
    (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length weight))) pub.checked
  have h3 := allocateCost a .opened (bothChildren a inner rest) (readState a.b (bytes a.initial.mem) a.queue).count 40
    (Sum.elim List.length (Sum.elim List.length weight)) pub.costAction
  have h4 := pub.seen.costBound rest weight
  have h5 : (finishOpenLog a.b (readState a.b (bytes a.initial.mem) a.queue).count).length ≤ 5 := by simp [finishOpenLog]
  exact Nat.le_trans (costFive _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5) (by decide)

end Quic.StreamTell.ARM64
