import Proofs.QuicStreamTellARM64Iterate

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

variable {q : Move} {len i n : Nat}

theorem moveAll (e : Loaded l a) (shift : Shift a.b q len)
    (loop : Moving a m slots q len s i n) :
    ∃ t, Path engine os.profile a.b (shiftLog a.b q i n) s t ∧
      Active a t 524 ∧ Installed os.profile a.b (copiedBytes q len m) (bytes t.mem) slots := by
  induction n generalizing i s with
  | zero =>
    have eq : i = len := loop.remaining
    have h := loop.active
    have result := loop.bank
    rw [eq] at result
    exact ⟨s,.nil _,h,result⟩
  | succ n ih =>
    obtain ⟨u,one,next⟩ := iterateByte e shift loop
    obtain ⟨t,rest,done,result⟩ := ih next
    exact ⟨t,one.append rest,done,result⟩

theorem compactBytes (e : Loaded l a) (shift : Shift a.b q len) (pos : 0 < len)
    (act : Active a s 508) (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (src : reg s 1 = q.src) (dst : reg s 0 = q.dst) (count : reg s 2 = BitVec.ofNat 64 len) :
    ∃ t, Path engine os.profile a.b (shiftLog a.b q 0 len) s t ∧
      Active a t 524 ∧ Installed os.profile a.b (copiedBytes q len m) (bytes t.mem) slots := by
  apply moveAll e shift
  refine ⟨by rw [progressPC,if_neg (Nat.ne_of_gt pos)];exact act,?_,Nat.zero_add _,?_,?_,count⟩
  · rw [copiedZero];exact bank
  · simpa [atByte] using src
  · simpa [atByte] using dst

end Quic.StreamTell.ARM64
