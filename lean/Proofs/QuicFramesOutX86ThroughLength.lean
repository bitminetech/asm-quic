import Proofs.QuicFramesOutX86StageLength
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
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

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


structure AfterLength (a : Invocation os) (t : Cpu) (q : Quic.FramesOut.State) : Prop where
  active : Active a t 845 (sizeCursor a.b q)
  pair : LengthPair os.profile a.b q (bytes t.mem)
  state : ∃ m, Installed os.profile a.b m (bytes t.mem) (sizeSlots a q) ∧
    DataView os.profile a.b (bytes a.initial.mem) m (offsetState a.b q)

noncomputable def lengthTrace (α : Type) (a : Invocation os) :
    List (Observation (Sum Quic.Put24.Contract.Public α)) :=
  (stageLengthLog os.profile a.b).map Observation.step ++
    ([callEvent os.profile a.b .cryptoLength].map Observation.step ++
      [.nested .length (.inl (lengthKey os.profile a.b a.calls))])

theorem lengthCost {α : Type} (charge : α → Nat) (a : Invocation os) :
    cost (lengthCharge os.profile charge) (lengthTrace α a) ≤ 20 := by
  cases os <;> exact of_decide_eq_true rfl

theorem throughLength (e : Loaded l a) (z : LengthImage a) (rest : Children Cpu)
    (before : AfterOffset a s q) :
    ∃ t, Route engine os.profile a.b (lengthChildren a rest) (lengthTrace rest.Log a) s t ∧
      AfterLength a t q := by
  obtain ⟨u,setup,ready⟩ := stageLength e before
  have act := ready.active
  obtain ⟨m,bank,view⟩ := ready.state
  have dest : canonical (a.b.child .length) = true := by
    apply (z.executable _ _).2
    simp [lengthCode,Region.Contains]
    cases os <;> decide
  obtain ⟨call,arr⟩ := launch .cryptoLength e act bank dest
  have link : resume a.b .cryptoLength = continuation (a.calls (lengthSite os.profile)) := resume_eq e _
  have value := arr.bank.value 32 (sendWord a.b q) (.head _)
  have live : AtLength a q (invoke a.b .cryptoLength u) := by
    refine ⟨arr.frame,?_,arr.pc,arr.live,arr.direction,arr.sp,
      ready.arg,ready.out,arr.link.trans link⟩
    cases os <;> exact value
  obtain ⟨t,run,post⟩ := live.invoke e z rest
  have slots := post.result.install e.geometry arr.bank (by
    cases os <;> simp [sizeSlots,cryptoSlots,dataSlots,saved,sharedOffset,Quic.HeapAlloc.X86_64.OS.profile])
  have pc := post.pc
  rw [← link] at pc
  refine ⟨t,.append (.block setup (stageLengthScope e))
    (.append (.block call (callScope e .cryptoLength)) run),?_,post.result.pair,m,slots,view⟩
  refine ⟨post.framed,pc,post.sp,?_,?_,?_,?_,?_,?_,post.live,?_,post.ambient.trans act.ambient⟩
  · rw [post.kept];exact act.arena
  · rw [post.kept];exact act.sprec
  · rw [post.kept];exact act.space
  · rw [post.kept];exact act.connection
  · rw [post.kept];exact act.cursor
  · rw [post.kept];exact act.limit
  · exact (congrArg Prod.fst post.ambient).trans act.direction

end Quic.FramesOut.X86_64
