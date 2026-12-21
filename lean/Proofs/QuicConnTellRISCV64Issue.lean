import Proofs.QuicConnTellRISCV64Sequence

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


variable {z : VisitLinks .linuxRV} {j : NoticeSite} {m : Bytes}
    {slots : List (Nat × Address)} {q : Request} {c : Cursor}
    {xs : List Stream} {tx : Nat → List Nat}

theorem ask (e : Loaded l a) (image : Images a z) (act : Active l a s (roomStart j))
    (input : Inputs a.b m xs tx) (rq : readRequest a.b m = q) (cur : readCursor a.b m = c)
    (bank : Installed .linuxRV a.b m (bytes a s) slots) (space : Space .linuxRV slots) :
    ∃ t, Segment a z (.query j) 19 s t ∧
      Active l a t (if j.size ≤ room q c then roomFitsPC j else 504) ∧
      Installed .linuxRV a.b m (bytes a t) slots := by
  obtain ⟨log,t,run,back,bt,_,_,_,seen⟩ := checkRoom e image.room
    (noticeBody a (walkChildren a z)) act input rq cur bank space.shared
  have eq : requiredSpace j = j.size := by cases j <;> rfl
  rw [checkedPC,eq] at back
  have pos : (if room q c < j.size then 504 else roomFitsPC j) =
      (if j.size ≤ room q c then roomFitsPC j else 504) := by
    split <;> split <;> omega
  rw [pos] at back
  refine ⟨t,⟨_,run,?_,?_⟩,back,bt⟩
  · rw [Seen];exact ⟨log,seen,rfl⟩
  · exact decisionCost a j (noticeBody a (walkChildren a z)) log
      (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length walkWeight))) seen

theorem issue (e : Loaded l a) (image : Images a z) (act : Active l a s (roomFitsPC j))
    (input : Inputs a.b m xs tx) (rq : readRequest a.b m = q) (cur : readCursor a.b m = c)
    (bank : Installed .linuxRV a.b m (bytes a s) slots) (space : Space .linuxRV slots)
    (fit : j.size ≤ room q c) :
    ∃ t, Segment a z (.notify j c.count q.key.length) 1313 s t ∧
      Active l a t (publishedPC j) ∧ Installed .linuxRV a.b (notification a.b m q c j) (bytes a t) slots := by
  obtain ⟨log,t,run,back,bt,seen,bound⟩ := writeNotice e image.notices (walkChildren a z) act bank
    space.action space.shared (input.ready e.geometry j rq cur fit) (input.details e.geometry rq cur)
  refine ⟨t,⟨_,run,?_,bound walkWeight⟩,back,bt⟩
  rw [Seen];exact ⟨log,seen,rfl⟩

end Quic.ConnTell.RISCV64
