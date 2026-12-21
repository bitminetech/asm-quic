import Proofs.QuicFramesOutCopyFacts
import Proofs.QuicFramesOutX86CopyUnique
import Proofs.QuicCopyX86Baseline
import Proofs.QuicFramesOutX86CopyAdmit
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


structure CopyDone (a : Invocation os) (q : Quic.FramesOut.State) (n : Nat) (s t : Cpu) : Prop where
  witness : copyWitness a s t (copyEvents a q n)
  bound : (copyEvents a q n).length ≤ 7 * (sendCount a.b q) + 9
  memory : Copy.Copied s.mem.read t.mem.read (payload a q n).dst (payload a q n).src (payload a q n).count
  live : t.ms = none
  sp : t.regs.rsp = s.regs.rsp + 8
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s
  regs : ∀ r, Quic.HeapAlloc.X86_64.preserved r → t.regs.get r = s.regs.get r

theorem AtCopy.execute (k : AtCopy a q n s) (e : Loaded l a) (image : CopyImage a) :
    ∃ t, CopyDone a q n s t := by
  let l := copyLoad os (a.calls (copySite os.profile))
  let model := Quic.Copy.X86_64.registered (copyOS os)
  have checked : Equal (Copy.Registered.requirements model) :=
    by
      cases os
      · exact Quic.Copy.X86_64.linux_equal
      · exact Quic.Copy.X86_64.macos_equal
      · exact Quic.Copy.X86_64.windows_equal
  have entry : l.actualEntry = (a.b.child .copy) := by cases os <;> exact copyTarget e.located
  have ret : Copy.Registered.continuation l = continuation (a.calls (copySite os.profile)) := by cases os <;> rfl
  have len : (payload a q n).count = (sendCount a.b q) := rfl
  have sz : Copy.Registered.imageSize (copyOS os).profile = Copy.Registered.imageSize os.profile := by
    cases os <;> rfl
  obtain ⟨d,ds,key,ready⟩ := k.granted e image
  let z : model.Initial := ⟨l,d⟩
  have pub : model.key l z = payload a q n := key
  obtain ⟨t,run,mem,abi,frame,bound,pcs⟩ := copyFacts checked (l := l) (s := z) ready
  rw [pub] at run mem bound pcs
  rw [sz] at pcs
  let raw := Quic.Copy.X86_64.expectedTrace (payload a q n).entry (payload a q n).dst
    (payload a q n).src (payload a q n).countPointer (payload a q n).stack (payload a q n).count
  have rawExec : Quic.Copy.X86_64.Executes (a.b.child .copy) raw s t := by
    unfold raw
    rw [← key,← entry]
    have path : Quic.Copy.X86_64.Executes l.actualEntry
        (Quic.Copy.X86_64.expectedTrace l.actualEntry d.cpu.regs.rdi d.cpu.regs.rsi
          d.cpu.regs.rdx d.cpu.regs.rsp d.entry.count) d.cpu t := run.2
    rw [← ds]; exact path
  have early := copyEarly raw Quic.Copy.X86_64.registeredAccess e.geometry e.bound image.apart pcs
  refine ⟨t,⟨⟨raw,⟨rawExec,early,abi.1.trans ret⟩,rfl,d,ds,ready,run⟩,?_,?_,abi.2.1,?_,?_,?_⟩⟩
  · change (copyEvents a q n).length ≤ (payload a q n).count + 4 at bound
    rw [len] at bound; omega
  · rw [← ds];exact mem
  · rw [← ds];exact abi.2.2
  · rw [← ds]
    exact congrArg (fun v => (v.1.df,v.2)) (show Quic.Copy.X86_64.ambient t =
      Quic.Copy.X86_64.ambient d.cpu from frame.1)
  · intro r hr
    rw [← ds,frame.2]
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem AtCopy.run (k : AtCopy a q n s) (e : Loaded l a) (image : CopyImage a)
    (rest : Children Cpu) :
    ∃ t, Route engine os.profile a.b (copyChildren a rest)
      [.nested .copy (.inl (copyEvents a q n))] s t ∧ CopyDone a q n s t := by
  obtain ⟨t,done⟩ := k.execute e image
  have replay : copyRun a s t := by
    obtain ⟨raw,exec,_⟩ := done.witness
    exact ⟨raw,exec⟩
  exact ⟨t,.call .copy (copyPresent _) (congrArg some k.pc) replay done.witness
    (fun _ other => copyUnique replay other),done⟩

end Quic.FramesOut.X86_64
