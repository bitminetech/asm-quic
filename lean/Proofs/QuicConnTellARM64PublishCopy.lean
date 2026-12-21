import Proofs.QuicConnTellARM64CopyBack
import Proofs.QuicConnTellMoved

namespace Quic.ConnTell.ARM64
open Quic.Baseline Quic.ConnTell.Registered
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
variable {m : Bytes} {n : Nat} {record : Address} {q : Move} {slots : List (Nat × Address)}

structure CopyArgs (a : Invocation os) (q : Move) (n : Nat) (s : Arm64.State) : Prop where
  active : Active a s (callOffset (copyCall q.key))
  destination : reg s 0 = q.dst
  source : reg s 1 = q.src
  size : reg s 2 = cell os.profile a.b (countSlot os.profile)

def copySlots (a : Invocation os) (n : Nat) (slots : List (Nat × Address)) :=
  (countSlot os.profile,BitVec.ofNat 64 n)::slots

theorem CopyArgs.entry (h : CopyArgs a q n s) (e : Loaded l a) (room : PayloadRoom a.b q n) :
    let u := invoke a.b (copyCall q.key) s
    Launched a m (copySlots a n slots) (copyCall q.key) u → AtCopy a q n u := by
  intro u k
  have ret := k.link
  rw [resume_eq e,copyIndex] at ret
  have pc := k.pc
  rw [copyKind] at pc
  exact ⟨k.frame,room,k.bank.value _ _ List.mem_cons_self,pc,k.live,k.sp,
    h.destination,h.source,h.size,ret⟩

def copyLog (a : Invocation os) (rest : Children Arm64.State) (q : Move) (n : Nat) :
    List (Observation (copyChildren a rest).Log) :=
  [.step (callEvent a.b (copyCall q.key)),.nested .copy (.inl (copyEvents a q n))]

theorem publishCopy (e : Loaded l a) (z : CopyImage a) (rest : Children Arm64.State)
    (h : CopyArgs a q n s) (room : PayloadRoom a.b q n)
    (bank : Installed os.profile a.b m (bytes s.mem) (copySlots a n slots))
    (ptr : reg s 20 = record) :
    ∃ t, Route engine os.profile a.b (copyChildren a rest) (copyLog a rest q n) s t ∧
      Active a t (callOffset (copyCall q.key) + 4) ∧
      Installed os.profile a.b (copiedBytes q n m) (bytes t.mem) (copySlots a n slots) ∧
      reg t 20 = record ∧
      (copyEvents a q n).length ≤ 7*n + 9 := by
  obtain ⟨path,launched⟩ := launch (copyCall q.key) e h.active bank
  have admitted := h.entry e room launched
  obtain ⟨t,run,done⟩ := admitted.run e z rest
  obtain ⟨act,final,h1⟩ := copyBack e h.active ptr admitted done launched.bank
  exact ⟨t,(Route.block path (callScope e (copyCall q.key))).append run,act,final,h1,done.bound⟩

end Quic.ConnTell.ARM64
