import Proofs.QuicOnStreamWriteX86CopyGrant
import Proofs.QuicOnStreamWriteCopyFacts

namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def copyEvents (a : Invocation os) := Quic.Copy.X86_64.traceAt (payload a)

structure CopyDone (a : Invocation os) (s t : Cpu) : Prop where
  witness : copyWitness a s t (copyEvents a)
  bound : (copyEvents a).length ≤ 7 * a.x.count + 9
  memory : Copy.Copied s.mem.read t.mem.read (payload a).dst (payload a).src (payload a).count
  live : t.ms = none
  sp : t.regs.rsp = s.regs.rsp + 8
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s
  regs : ∀ r, Quic.HeapAlloc.X86_64.preserved r → t.regs.get r = s.regs.get r

theorem copy_exec (e : Loaded load a) (k : CopyReady a s) (room : Space a.x)
    (more : 0 < a.x.count) : ∃ t, CopyDone a s t := by
  let l := copyLoad os a.calls.copy
  let model := Quic.Copy.X86_64.registered (copyOS os)
  have checked : Equal (Copy.Registered.requirements model) :=
    (coverage_checked os).2.2.1
  have entry : l.actualEntry = a.b.copy := by cases os <;> exact e.located.copy.symm
  have ret : Copy.Registered.continuation l = continuation a.calls.copy := by cases os <;> rfl
  have len : (payload a).count = a.x.count := by simp only [payload,Buffers.copyBuffers]
  have sz : Copy.Registered.imageSize (copyOS os).profile = Copy.Registered.imageSize os.profile := by
    cases os <;> rfl
  obtain ⟨d,ds,key,ready⟩ := copy_entry e k room more
  let z : model.Initial := ⟨l,d⟩
  have pub : model.key l z = payload a := key
  obtain ⟨t,run,mem,abi,frame,bound,pcs⟩ := copy_facts checked (l := l) (s := z) ready
  rw [pub] at run mem bound pcs
  rw [sz] at pcs
  let raw := Quic.Copy.X86_64.expectedTrace (payload a).entry (payload a).dst
    (payload a).src (payload a).countPointer (payload a).stack (payload a).count
  have rawExec : Quic.Copy.X86_64.Executes a.b.copy raw s t := by
    unfold raw
    rw [← key,← entry]
    have path : Quic.Copy.X86_64.Executes l.actualEntry
        (Quic.Copy.X86_64.expectedTrace l.actualEntry d.cpu.regs.rdi d.cpu.regs.rsi
          d.cpu.regs.rdx d.cpu.regs.rsp d.entry.count) d.cpu t := run.2
    rw [← ds]; exact path
  have early := copy_early raw Quic.Copy.X86_64.registeredAccess e.geometry pcs _ (copy_ret e)
  refine ⟨t,⟨⟨raw,⟨rawExec,early,abi.1.trans ret⟩,rfl,d,ds,ready,run⟩,?_,?_,abi.2.1,?_,?_,?_⟩⟩
  · change (copyEvents a).length ≤ (payload a).count + 4 at bound
    rw [len] at bound; omega
  · rw [← ds];exact mem
  · rw [← ds];exact abi.2.2
  · rw [← ds]
    exact congrArg (fun v => (v.1.df,v.2)) (show Quic.Copy.X86_64.ambient t =
      Quic.Copy.X86_64.ambient d.cpu from frame.1)
  · intro r hr
    rw [← ds,frame.2]
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end Quic.OnStreamWrite.X86_64
