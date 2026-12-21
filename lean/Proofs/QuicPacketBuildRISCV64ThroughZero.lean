import Proofs.QuicPacketBuildCleared
import Proofs.QuicPacketBuildRISCV64ZeroBack

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered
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



variable {t : RAMMachine} {d : Address}

def clearRoute (α : Type) (a : Invocation) :
    List (Observation (Sum SpaceLog (Sum ZeroLog α))) :=
  ((spaceRoute (Sum ZeroLog α) a.b a.b.selection a.initial ++
    (zeroSetupLog a.b).map Observation.step) ++
    [Observation.step (callEvent a.b .clear)]) ++
    [.nested .clear (.inr (.inl (zeroEvents a)))]

def kept (a : Invocation) := dataSlots a

structure Cleared (a : Invocation) (l : Load .linuxRV) (t : RAMMachine) : Prop where
  active : Active l a t 76 (BitVec.ofNat 64 a.b.start)
  bank : Installed .linuxRV a.b (cleared a.b (bytes a a.initial))
    (bytes a t) (kept a)
  sprec : HasWord t 24 a.b.sprec

theorem throughClear (e : Loaded l a) (space : SpaceImage a) (z : ZeroImage a) (rest : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b (spaceChildren a (zeroChildren a rest))
      (clearRoute rest.Log a) a.initial t ∧ Cleared a l t ∧ (zeroEvents a).length ≤ 806 := by
  obtain ⟨r,first,active,stored⟩ := throughSpace e space (zeroChildren a rest)
    a.b.selection e.geometry.selection.1
  obtain ⟨s,prep,act,bank,dst,count,ptr⟩ := zeroSetup e active stored
  obtain ⟨call,arr⟩ := launch .clear e act bank z.aligned
  have link : resume a.b .clear = continuation (a.calls (zeroSite .linuxRV)) := resume_eq e _
  have value := arr.bank.value 176 160 List.mem_cons_self
  let u := callStep l.actualEntry (callOffset .clear) (a.b.child .clear) s
  have live : AtZero a u := by
    refine ⟨arr.frame,?_,arr.pc,arr.sp,dst.callKeep (by decide),count.callKeep (by decide),arr.link.trans (congrArg some link)⟩
    exact value
  obtain ⟨t,post⟩ := zero_exec e z live
  have replay : zeroRun a u t := by
    obtain ⟨raw,exec,_⟩ := post.witness
    exact ⟨raw,exec⟩
  have step : Route engine .linuxRV a.b (spaceChildren a (zeroChildren a rest))
      [.nested .clear (.inr (.inl (zeroEvents a)))] u t :=
    .call .clear (zeroPresent _) live.pc replay post.witness
      (fun _ other => zeroUnique replay other)
  have after := zeroBack e act live post
  have memory := arr.bank.drop.clear e.geometry
    (zero_view a u) (zero_view a t) post.memory
  refine ⟨t,.append (.append (.append first (.block prep (zeroSetupScope e)))
    (.block call (callScope e .clear))) step,⟨after,memory,?_⟩,post.bound⟩
  have keep : HasWord u 24 a.b.sprec := ptr.callKeep (by decide)
  unfold HasWord
  rw [if_neg (by decide),post.regs _ (by unfold Quic.Zero.RISCV64.ZeroScratch;decide)]
  exact keep

end Quic.PacketBuild.RISCV64
