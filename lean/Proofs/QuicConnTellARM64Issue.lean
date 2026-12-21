import Proofs.QuicConnTellARM64Sequence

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


variable {z : VisitLinks os.profile} {j : NoticeSite} {m : Bytes}
    {slots : List (Nat × Address)} {q : Request} {c : Cursor}
    {xs : List Stream} {tx : Nat → List Nat}

theorem ask (e : Loaded l a) (image : Images a z) (act : Active a s (roomStart j))
    (input : Inputs a.b m xs tx) (rq : readRequest a.b m = q) (cur : readCursor a.b m = c)
    (bank : Installed os.profile a.b m (bytes s.mem) slots) (space : Space os.profile slots) :
    ∃ t, Segment a z (.query j) 19 s t ∧
      Active a t (if j.size ≤ room q c then roomFitsPC j else 636) ∧
      Installed os.profile a.b m (bytes t.mem) slots := by
  obtain ⟨log,t,run,back,bt,_,_,_,seen⟩ := checkRoom e image.room
    (noticeBody a (walkChildren a z)) act input rq cur bank space.shared
  have eq : requiredSpace j = j.size := by cases j <;> rfl
  rw [checkedPC,eq] at back
  have pos : (if room q c < j.size then 636 else roomFitsPC j) =
      (if j.size ≤ room q c then roomFitsPC j else 636) := by
    split <;> split <;> omega
  rw [pos] at back
  refine ⟨t,⟨_,run,?_,?_⟩,back,bt⟩
  · rw [Seen];exact ⟨log,seen,rfl⟩
  · exact decisionCost a j (noticeBody a (walkChildren a z)) log
      (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length walkWeight))) seen

theorem issue (e : Loaded l a) (image : Images a z) (act : Active a s (roomFitsPC j))
    (input : Inputs a.b m xs tx) (rq : readRequest a.b m = q) (cur : readCursor a.b m = c)
    (bank : Installed os.profile a.b m (bytes s.mem) slots) (space : Space os.profile slots)
    (fit : j.size ≤ room q c) :
    ∃ t, Segment a z (.notify j c.count q.key.length) 1313 s t ∧
      Active a t (publishedPC j) ∧ Installed os.profile a.b (notification a.b m q c j) (bytes t.mem) slots := by
  obtain ⟨log,t,run,back,bt,seen,bound⟩ := writeNotice e image.notices (walkChildren a z) act bank
    space.action space.shared (input.ready e.geometry j rq cur fit) (input.details e.geometry rq cur)
  refine ⟨t,⟨_,run,?_,bound walkWeight⟩,back,bt⟩
  rw [Seen];exact ⟨log,seen,rfl⟩

end Quic.ConnTell.ARM64
