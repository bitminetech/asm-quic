import Proofs.QuicPacketBuildZeroFacts
import Proofs.QuicPacketBuildARM64ZeroUnique
import Proofs.QuicZeroARM64Baseline
import Proofs.QuicPacketBuildARM64ZeroAdmit

namespace Quic.PacketBuild.ARM64
open Quic.Baseline Quic.PacketBuild.Registered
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



structure ZeroDone (a : Invocation os) (s t : Arm64.State) : Prop where
  witness : zeroWitness a s t (zeroEvents a)
  bound : (zeroEvents a).length ≤ 806
  memory : Zero.Zeroed s.mem.read8 t.mem.read8 (clearKey a).dst (clearKey a).count
  live : t.status = .Running
  frame : Quic.Zero.ARM64.Frame s t

theorem AtZero.execute (k : AtZero a s) (e : Loaded l a) (image : ZeroImage a) :
    ∃ t, ZeroDone a s t := by
  let l := zeroLoad os (a.calls (zeroSite os.profile))
  let model := Quic.Zero.ARM64.registered (zeroOS os)
  have checked : Equal (Zero.Registered.requirements model) :=
    by
      cases os
      · exact Quic.Zero.ARM64.linux_equal
      · exact Quic.Zero.ARM64.windows_equal
      · exact Quic.Zero.ARM64.macos_equal
  have entry : l.actualEntry = (a.b.child .clear) := by cases os <;> exact zeroTarget e.located
  have ret : Zero.Registered.continuation l = continuation (a.calls (zeroSite os.profile)) := by cases os <;> rfl
  have len : (clearKey a).count = (160) := rfl
  have sz : Zero.Registered.imageSize (zeroOS os).profile = Zero.Registered.imageSize os.profile := by
    cases os <;> rfl
  obtain ⟨ready,key⟩ := k.granted e image
  have pub : model.key l s = clearKey a := key
  obtain ⟨t,run,mem,abi,frame,bound,pcs⟩ := zeroFacts checked (l := l) (s := s) ready
  rw [pub] at run mem bound pcs
  rw [sz] at pcs
  have exec : Quic.Zero.ARM64.Executes l.actualEntry
      (Quic.Zero.ARM64.expectedTrace l.actualEntry (Quic.Zero.ARM64.getDst s)
        (Quic.Zero.ARM64.getCount s)
        (s.mem.read64 (Quic.Zero.ARM64.getCount s)).toNat) s t := run.2
  have eq : clearKey a = Quic.Zero.ARM64.key (os := zeroOS os) l s := key.symm
  let raw := Quic.Zero.ARM64.expectedTrace (clearKey a).entry (clearKey a).dst
    (clearKey a).countPointer (clearKey a).count
  have rawExec : Quic.Zero.ARM64.Executes (a.b.child .clear) raw s t := by
    unfold raw
    rw [eq,← entry]
    exact exec
  have early := zeroEarly raw Quic.Zero.ARM64.registeredAccess e.geometry e.incoming.1 e.located e.link image.apart pcs
  refine ⟨t,⟨⟨raw,⟨rawExec,early,abi.1.trans ret⟩,rfl,ready,run⟩,?_,mem,abi.2,frame⟩⟩
  change (zeroEvents a).length ≤ 4 * (clearKey a).count + 6 at bound
  rw [len] at bound
  omega

theorem AtZero.run (k : AtZero a s) (e : Loaded l a) (image : ZeroImage a)
    (rest : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b (zeroChildren a rest)
      [.nested .clear (.inl (zeroEvents a))] s t ∧ ZeroDone a s t := by
  obtain ⟨t,done⟩ := k.execute e image
  have replay : zeroRun a s t := by
    obtain ⟨raw,exec,_⟩ := done.witness
    exact ⟨raw,exec⟩
  exact ⟨t,.call .clear (zeroPresent _) (congrArg some k.pc) replay done.witness
    (fun _ other => zeroUnique replay other),done⟩

end Quic.PacketBuild.ARM64
