import Proofs.QuicPacketBuildZeroFacts
import Proofs.QuicPacketBuildX86ZeroUnique
import Proofs.QuicZeroX86Baseline
import Proofs.QuicPacketBuildX86ZeroAdmit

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



structure ZeroDone (a : Invocation os) (s t : Cpu) : Prop where
  witness : zeroWitness a s t (zeroEvents a)
  bound : (zeroEvents a).length ≤ 806
  memory : Zero.Zeroed s.mem.read t.mem.read (clearKey a).dst (clearKey a).count
  live : t.ms = none
  sp : t.regs.rsp = s.regs.rsp + 8
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s
  regs : ∀ r, Quic.HeapAlloc.X86_64.preserved r → t.regs.get r = s.regs.get r

theorem AtZero.execute (k : AtZero a s) (e : Loaded l a) (image : ZeroImage a) :
    ∃ t, ZeroDone a s t := by
  let l := zeroLoad os (a.calls (zeroSite os.profile))
  let model := Quic.Zero.X86_64.registered (zeroOS os)
  have checked : Equal (Zero.Registered.requirements model) :=
    by
      cases os
      · exact Quic.Zero.X86_64.linux_equal
      · exact Quic.Zero.X86_64.macos_equal
      · exact Quic.Zero.X86_64.windows_equal
  have entry : l.actualEntry = (a.b.child .clear) := by cases os <;> exact zeroTarget e.located
  have ret : Zero.Registered.continuation l = continuation (a.calls (zeroSite os.profile)) := by cases os <;> rfl
  have len : (clearKey a).count = (160) := rfl
  have sz : Zero.Registered.imageSize (zeroOS os).profile = Zero.Registered.imageSize os.profile := by
    cases os <;> rfl
  obtain ⟨d,ds,key,ready⟩ := k.granted e image
  let z : model.Initial := ⟨l,d⟩
  have pub : model.key l z = clearKey a := key
  obtain ⟨t,run,mem,abi,frame,bound,pcs⟩ := zeroFacts checked (l := l) (s := z) ready
  rw [pub] at run mem bound pcs
  rw [sz] at pcs
  let raw := Quic.Zero.X86_64.expectedTrace (clearKey a).entry (clearKey a).dst
    (clearKey a).countPointer (clearKey a).stack (clearKey a).count
  have rawExec : Quic.Zero.X86_64.Executes (a.b.child .clear) raw s t := by
    unfold raw
    rw [← key,← entry]
    have path : Quic.Zero.X86_64.Executes l.actualEntry
        (Quic.Zero.X86_64.expectedTrace l.actualEntry d.cpu.regs.rdi d.cpu.regs.rsi
          d.cpu.regs.rsp d.entry.count) d.cpu t := run.2
    rw [← ds]; exact path
  have early := zeroEarly raw Quic.Zero.X86_64.registeredAccess e.geometry e.incoming.1 e.located e.link image.apart pcs
  refine ⟨t,⟨⟨raw,⟨rawExec,early,abi.1.trans ret⟩,rfl,d,ds,ready,run⟩,?_,?_,abi.2.1,?_,?_,?_⟩⟩
  · change (zeroEvents a).length ≤ (clearKey a).count + 4 at bound
    rw [len] at bound; omega
  · rw [← ds];exact mem
  · rw [← ds];exact abi.2.2
  · rw [← ds]
    exact congrArg (fun v => (v.1.df,v.2)) (show Quic.Zero.X86_64.ambient t =
      Quic.Zero.X86_64.ambient d.cpu from frame.1)
  · intro r hr
    rw [← ds,frame.2]
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem AtZero.run (k : AtZero a s) (e : Loaded l a) (image : ZeroImage a)
    (rest : Children Cpu) :
    ∃ t, Route engine os.profile a.b (zeroChildren a rest)
      [.nested .clear (.inl (zeroEvents a))] s t ∧ ZeroDone a s t := by
  obtain ⟨t,done⟩ := k.execute e image
  have replay : zeroRun a s t := by
    obtain ⟨raw,exec,_⟩ := done.witness
    exact ⟨raw,exec⟩
  exact ⟨t,.call .clear (zeroPresent _) (congrArg some k.pc) replay done.witness
    (fun _ other => zeroUnique replay other),done⟩

end Quic.PacketBuild.X86_64
