import Proofs.QuicFramesOutARM64StageLength
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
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

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


structure AfterLength (a : Invocation os) (t : Arm64.State) (q : Quic.FramesOut.State) : Prop where
  active : Active a t 772 (sizeCursor a.b q)
  pair : LengthPair os.profile a.b q (bytes t.mem)
  state : ∃ m, Installed os.profile a.b m (bytes t.mem) (sizeSlots a q) ∧
    DataView os.profile a.b (bytes a.initial.mem) m (offsetState a.b q)

noncomputable def lengthTrace (α : Type) (a : Invocation os) :
    List (Observation (Sum Quic.Put24.Contract.Public α)) :=
  (stageLengthLog os.profile a.b).map Observation.step ++
    ([callEvent a.b .cryptoLength].map Observation.step ++
      [.nested .length (.inl (lengthKey os.profile a.b a.calls))])

theorem lengthCost {α : Type} (charge : α → Nat) (a : Invocation os) :
    cost (lengthCharge os.profile charge) (lengthTrace α a) ≤ 20 := by
  cases os <;> exact of_decide_eq_true rfl

theorem throughLength (e : Loaded l a) (z : LengthImage a) (rest : Children Arm64.State)
    (before : AfterOffset a s q) :
    ∃ t, Route engine os.profile a.b (lengthChildren a rest) (lengthTrace rest.Log a) s t ∧
      AfterLength a t q := by
  obtain ⟨u,setup,ready⟩ := stageLength e before
  have act := ready.active
  obtain ⟨m,bank,view⟩ := ready.state
  obtain ⟨call,arr⟩ := launch .cryptoLength e act bank
  have link : resume a.b .cryptoLength = continuation (a.calls (lengthSite os.profile)) := resume_eq e _
  have value := arr.bank.value 0 (sendWord a.b q) (.tail _ (.head _))
  have live : AtLength a q (invoke a.b .cryptoLength u) := by
    refine ⟨arr.frame,?_,arr.pc,arr.live,arr.sp,
      ready.arg,ready.out,arr.link.trans link⟩
    cases os <;> exact value
  obtain ⟨t,run,post⟩ := live.invoke e z rest
  have slots := post.result.install e.geometry arr.bank (by
    cases os <;> simp [sizeSlots,cryptoSlots,dataSlots,saved,sharedOffset,Quic.HeapAlloc.ARM64.OS.profile])
  have pc := post.pc
  rw [← link] at pc
  refine ⟨t,.append (.block setup (stageLengthScope e))
    (.append (.block call (callScope e .cryptoLength)) run),?_,post.result.pair,m,slots,view⟩
  refine ⟨post.framed,pc,post.sp.trans act.sp,?_,?_,?_,?_,?_,?_,?_,?_,?_,post.live,
    post.vectors.trans act.vectors,?_⟩
  · exact (post.kept 27 (by decide)).trans act.arena
  · exact (post.kept 23 (by decide)).trans act.packet
  · exact (post.kept 19 (by decide)).trans act.connection
  · exact (post.kept 21 (by decide)).trans act.cursor
  · exact (post.kept 22 (by decide)).trans act.limit
  · exact (post.kept 24 (by decide)).trans act.start
  · exact (post.kept 25 (by decide)).trans act.report
  · exact (post.kept 26 (by decide)).trans act.sprec
  · exact (post.kept 20 (by decide)).trans act.space
  · exact (post.kept 18 (by decide)).trans act.platform

end Quic.FramesOut.ARM64
