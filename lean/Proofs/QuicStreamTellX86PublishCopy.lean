import Proofs.QuicStreamTellX86CopySetup
import Proofs.QuicStreamTellMoved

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
variable {m : Bytes} {n count : Nat} {x : Segment} {off ptr : Address} {q : Move}

theorem CopyArgs.entry (h : CopyArgs a q n s) (e : Loaded l a) (room : PayloadRoom a.b q n) :
    let u := invoke a.b .moveData s
    Launched a m (copySlots a n) .moveData u → AtCopy a q n u := by
  intro u k
  have ret := k.link
  rw [resume_eq e] at ret
  exact ⟨k.frame,room,k.bank.value _ _ List.mem_cons_self,k.pc,k.live,k.direction,k.sp,
    h.destination,h.source,h.size,ret⟩

def copyLog (a : Invocation os) (rest : Children Cpu) (q : Move) (n : Nat) :
    List (Observation (copyChildren a rest).Log) :=
  [.step (callEvent os.profile a.b .moveData),.nested .copy (.inl (copyEvents a q n))]

theorem publishCopy (e : Loaded l a) (z : CopyImage a) (rest : Children Cpu)
    (h : CopyArgs a q n s) (room : PayloadRoom a.b q n)
    (bank : Installed os.profile a.b m (bytes s.mem) (copySlots a n))
    (head : HeadReg s off) (base : BlockReg s ptr) :
    ∃ t, Route engine os.profile a.b (copyChildren a rest) (copyLog a rest q n) s t ∧
      Active a t (callOffset .moveData + 5) ∧
      Installed os.profile a.b (copiedBytes q n m) (bytes t.mem) (copySlots a n) ∧
      HeadReg t off ∧ BlockReg t ptr ∧ Selected t n ∧
      (copyEvents a q n).length ≤ 7*n + 9 := by
  have dest : canonical (a.b.child .copy) = true := by
    apply (z.executable _ _).2
    exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by cases os <;> unfold copyCode <;> dsimp only <;> decide)⟩
  obtain ⟨path,launched⟩ := launch .moveData e h.active bank dest
  have admitted := h.entry e room launched
  obtain ⟨t,run,done⟩ := admitted.run e z rest
  obtain ⟨act,final,h1,b1,n1⟩ := copyBack e h.active head base h.selected admitted done launched.bank
  exact ⟨t,(Route.block path (callScope e .moveData)).append run,act,final,h1,b1,n1,done.bound⟩

end Quic.StreamTell.X86_64
