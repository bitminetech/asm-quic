import Proofs.QuicStreamTellX86Iterate

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Move} {len i n : Nat}

theorem moveAll (e : Loaded l a) (shift : Shift a.b q len)
    (loop : Moving a m slots q len s i n) :
    ∃ t, Path engine os.profile a.b (shiftLog a.b q i n) s t ∧
      Active a t 517 ∧ Installed os.profile a.b (copiedBytes q len m) (bytes t.mem) slots := by
  induction n generalizing i s with
  | zero =>
    have eq : i = len := loop.remaining
    have h := loop.active
    have result := loop.bank
    rw [eq] at result
    have zero : s.regs.rcx = 0 := loop.count
    have path := runREP e h (emptyStep _ h.live zero)
    have trace : observe s moveByte = ⟨a.b.entry+515,2,[]⟩ := by
      simp only [observe,moveByte,if_pos zero,h.pc];rfl
    rw [trace] at path
    have done : s.rip+2 = a.b.entry+517 := by rw [h.pc,BitVec.add_assoc];rfl
    exact ⟨_,path,⟨h.frame,done,h.sp,h.arena,h.actions,h.stream,h.connection,
      h.live,h.direction,h.ambient⟩,result⟩
  | succ n ih =>
    obtain ⟨u,one,next⟩ := iterateByte e shift loop
    obtain ⟨t,rest,done,result⟩ := ih next
    exact ⟨t,one.append rest,done,result⟩

theorem compactBytes (e : Loaded l a) (shift : Shift a.b q len) (pos : 0 < len)
    (act : Active a s 515) (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (src : s.regs.rsi = q.src) (dst : s.regs.rdi = q.dst) (count : s.regs.rcx = BitVec.ofNat 64 len) :
    ∃ t, Path engine os.profile a.b (shiftLog a.b q 0 len) s t ∧
      Active a t 517 ∧ Installed os.profile a.b (copiedBytes q len m) (bytes t.mem) slots := by
  apply moveAll e shift
  refine ⟨act,?_,Nat.zero_add _,?_,?_,count⟩
  · rw [copiedZero];exact bank
  · simpa [atByte] using src
  · simpa [atByte] using dst

end Quic.StreamTell.X86_64
