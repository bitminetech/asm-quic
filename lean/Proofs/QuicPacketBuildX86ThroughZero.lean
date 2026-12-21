import Proofs.QuicPacketBuildCleared
import Proofs.QuicPacketBuildX86ZeroBack

namespace Quic.PacketBuild.X86_64
open X86
open Quic.Baseline Quic.PacketBuild.Registered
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



variable {t : Cpu} {d : Address}

def clearRoute (α : Type) (a : Invocation os) :
    List (Observation (Sum SpaceLog (Sum ZeroLog α))) :=
  ((spaceRoute (Sum ZeroLog α) os.profile a.b a.b.selection ++
    (zeroSetupLog os.profile a.b).map Observation.step) ++
    [Observation.step (callEvent os.profile a.b .clear)]) ++
    [.nested .clear (.inr (.inl (zeroEvents a)))]

def kept (a : Invocation os) := (24,a.b.sprec) :: dataSlots a

structure Cleared (a : Invocation os) (t : Cpu) : Prop where
  active : Active a t 94 (BitVec.ofNat 64 a.b.start)
  bank : Installed os.profile a.b (cleared a.b (bytes a.initial.mem))
    (bytes t.mem) (kept a)

theorem throughClear (e : Loaded l a) (space : SpaceImage a) (z : ZeroImage a) (rest : Children Cpu) :
    ∃ t, Route engine os.profile a.b (spaceChildren a (zeroChildren a rest))
      (clearRoute rest.Log a) a.initial t ∧ Cleared a t ∧ (zeroEvents a).length ≤ 806 := by
  obtain ⟨r,first,active,stored⟩ := throughSpace e space (zeroChildren a rest)
    a.b.selection e.geometry.selection.1
  obtain ⟨s,prep,act,bank,dst,count⟩ := zeroSetup e active stored
  have dest : canonical (a.b.child .clear) = true := by
    apply (z.executable _ _).2
    simp [zeroCode,Region.Contains]
    cases os <;> decide
  obtain ⟨call,arr⟩ := launch .clear e act bank dest
  have link : resume a.b .clear = continuation (a.calls (zeroSite os.profile)) := resume_eq e _
  have value := arr.bank.value 96 160 List.mem_cons_self
  let u := invoke a.b .clear s
  have live : AtZero a u := by
    refine ⟨arr.frame,?_,arr.pc,arr.live,arr.direction,arr.sp,dst,?_,arr.link.trans link⟩
    · rw [show countSlot os.profile = 96 by cases os <;> rfl];exact value
    · rw [show countSlot os.profile = 96 by cases os <;> rfl];exact count
  obtain ⟨t,post⟩ := live.execute e z
  have replay : zeroRun a u t := by
    obtain ⟨raw,exec,_⟩ := post.witness
    exact ⟨raw,exec⟩
  have step : Route engine os.profile a.b (spaceChildren a (zeroChildren a rest))
      [.nested .clear (.inr (.inl (zeroEvents a)))] u t :=
    .call .clear (zeroPresent _) (congrArg some live.pc) replay post.witness
      (fun _ other => zeroUnique replay other)
  have after := zeroBack e act live post
  have memory := arr.bank.drop.clear e.geometry
    (Quic.StreamAdvance.X86_64.bytes_address u.mem)
    (Quic.StreamAdvance.X86_64.bytes_address t.mem) post.memory
  refine ⟨t,.append (.append (.append first (.block prep (zeroSetupScope e)))
    (.block call (callScope e .clear))) step,⟨after,memory⟩,post.bound⟩

end Quic.PacketBuild.X86_64
