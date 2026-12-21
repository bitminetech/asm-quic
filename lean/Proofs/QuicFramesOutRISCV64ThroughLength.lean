import Proofs.QuicFramesOutRISCV64StageLength
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutCryptoPlan

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

variable {q : Quic.FramesOut.State}


structure AfterLength (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) (q : Quic.FramesOut.State) : Prop where
  active : Active l a t 646 (sizeCursor a.b q)
  pair : LengthPair .linuxRV a.b q (bytes a t)
  state : ∃ m, Installed .linuxRV a.b m (bytes a t) (sizeSlots a q) ∧
    DataView .linuxRV a.b (bytes a a.initial) m (offsetState a.b q)

noncomputable def lengthTrace (α : Type) (a : Invocation) :
    List (Observation (Sum Quic.Put24.Contract.Public α)) :=
  (stageLengthLog a.b).map Observation.step ++
    ([callEvent a.b .cryptoLength].map Observation.step ++
      [.nested .length (.inl (lengthKey .linuxRV a.b a.calls))])

theorem lengthCost {α : Type} (charge : α → Nat) (a : Invocation) :
    cost (lengthCharge .linuxRV charge) (lengthTrace α a) ≤ 20 := by
  exact of_decide_eq_true rfl

theorem throughLength (e : Loaded l a) (z : LengthImage a) (rest : Children RAMMachine)
    (before : AfterOffset l a s q) :
    ∃ t, Route engine .linuxRV a.b (lengthChildren a rest) (lengthTrace rest.Log a) s t ∧
      AfterLength l a t q := by
  obtain ⟨u,setup,ready⟩ := stageLength e before
  have act := ready.active
  obtain ⟨m,bank,view⟩ := ready.state
  obtain ⟨call,arr⟩ := launch .cryptoLength e act bank z.aligned
  have link : resume a.b .cryptoLength = continuation (a.calls (lengthSite .linuxRV)) := resume_eq e _
  have value := arr.bank.value 112 (sendWord a.b q) (.tail _ (.head _))
  have live : AtLength a q (callStep l.actualEntry (callOffset .cryptoLength) (a.b.child .length) u) := by
    refine ⟨arr.frame,?_,arr.pc,arr.sp,
      ready.arg.callKeep (by decide),ready.out.callKeep (by decide),arr.link.trans (congrArg some link)⟩
    exact value
  obtain ⟨t,run,post⟩ := live.invoke e z rest
  have slots := post.result.install e.geometry arr.bank (by
    simp [sizeSlots,cryptoSlots,dataSlots,saved,sharedOffset])
  have pc := post.pc
  rw [← link] at pc
  refine ⟨t,.append (.block setup (stageLengthScope e))
    (.append (.block call (callScope e .cryptoLength)) run),?_,post.result.pair,m,slots,view⟩
  rw [resume,e.located.entry] at pc
  refine ⟨⟨pc,post.framed⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have keep : HasWord (callStep l.actualEntry (callOffset .cryptoLength) (a.b.child .length) u) 2 _ := act.sp.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset .cryptoLength) (a.b.child .length) u) 25 _ := act.arena.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset .cryptoLength) (a.b.child .length) u) 21 _ := act.packet.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset .cryptoLength) (a.b.child .length) u) 9 _ := act.connection.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset .cryptoLength) (a.b.child .length) u) 19 _ := act.cursor.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset .cryptoLength) (a.b.child .length) u) 20 _ := act.limit.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset .cryptoLength) (a.b.child .length) u) 23 _ := act.report.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset .cryptoLength) (a.b.child .length) u) 24 _ := act.sprec.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset .cryptoLength) (a.b.child .length) u) 18 _ := act.space.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep
  · have keep : HasWord (callStep l.actualEntry (callOffset .cryptoLength) (a.b.child .length) u) 22 _ := act.start.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),post.kept _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact keep

end Quic.FramesOut.RISCV64
