import Proofs.QuicStreamTellRISCV64Iterate

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Move} {len i n : Nat}

theorem moveAll (e : Loaded l a) (shift : Shift a.b q len)
    (loop : Moving l a m slots q len s i n) :
    ∃ t, Path engine .linuxRV a.b (shiftLog a.b q i n) s t ∧
      Active l a t 416 ∧ Installed .linuxRV a.b (copiedBytes q len m) (bytes a t) slots := by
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
    (act : Active l a s 400) (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (src : HasWord s 11 (q.src)) (dst : HasWord s 10 (q.dst)) (count : HasWord s 12 (BitVec.ofNat 64 len)) :
    ∃ t, Path engine .linuxRV a.b (shiftLog a.b q 0 len) s t ∧
      Active l a t 416 ∧ Installed .linuxRV a.b (copiedBytes q len m) (bytes a t) slots := by
  apply moveAll e shift
  refine ⟨by rw [progressPC,if_neg (Nat.ne_of_gt pos)];exact act,?_,Nat.zero_add _,?_,?_,count⟩
  · rw [copiedZero];exact bank
  · simpa [atByte] using src
  · simpa [atByte] using dst

end Quic.StreamTell.RISCV64
