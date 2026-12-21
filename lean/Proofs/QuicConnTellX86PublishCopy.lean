import Proofs.QuicConnTellX86CopyBack
import Proofs.QuicConnTellMoved

namespace Quic.ConnTell.X86_64
open X86
open Quic.Baseline Quic.ConnTell.Registered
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
variable {m : Bytes} {n : Nat} {record : Address} {q : Move} {slots : List (Nat × Address)}

structure CopyArgs (a : Invocation os) (q : Move) (n : Nat) (s : Cpu) : Prop where
  active : Active a s (callOffset (copyCall q.key))
  destination : s.regs.rdi = q.dst
  source : s.regs.rsi = q.src
  size : s.regs.rdx = cell os.profile a.b (countSlot os.profile)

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
  exact ⟨k.frame,room,k.bank.value _ _ List.mem_cons_self,pc,k.live,k.direction,k.sp,
    h.destination,h.source,h.size,ret⟩

def copyLog (a : Invocation os) (rest : Children Cpu) (q : Move) (n : Nat) :
    List (Observation (copyChildren a rest).Log) :=
  [.step (callEvent os.profile a.b (copyCall q.key)),.nested .copy (.inl (copyEvents a q n))]

theorem publishCopy (e : Loaded l a) (z : CopyImage a) (rest : Children Cpu)
    (h : CopyArgs a q n s) (room : PayloadRoom a.b q n)
    (bank : Installed os.profile a.b m (bytes s.mem) (copySlots a n slots))
    (ptr : s.regs.rbp = record) :
    ∃ t, Route engine os.profile a.b (copyChildren a rest) (copyLog a rest q n) s t ∧
      Active a t (callOffset (copyCall q.key) + 5) ∧
      Installed os.profile a.b (copiedBytes q n m) (bytes t.mem) (copySlots a n slots) ∧
      t.regs.rbp = record ∧
      (copyEvents a q n).length ≤ 7*n + 9 := by
  have dest : canonical (a.b.child .copy) = true := by
    apply (z.executable _ _).2
    exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by cases os <;> unfold copyCode <;> dsimp only <;> decide)⟩
  obtain ⟨path,launched⟩ := launch (copyCall q.key) e h.active bank (by rw [copyKind];exact dest)
  have admitted := h.entry e room launched
  obtain ⟨t,run,done⟩ := admitted.run e z rest
  obtain ⟨act,final,h1⟩ := copyBack e h.active ptr admitted done launched.bank
  exact ⟨t,(Route.block path (callScope e (copyCall q.key))).append run,act,final,h1,done.bound⟩

end Quic.ConnTell.X86_64
