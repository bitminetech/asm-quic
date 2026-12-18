import Proofs.QuicOnResetStreamX86Ready


namespace Quic.OnResetStream.X86_64

open X86
open Quic.Baseline Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.StreamDropRx.Registered (publicKey offsetWord stateBytes)

def DropHistory (os : OS) (key : StreamDropRx.Registered.Public) (es : List Event) : Prop :=
  ∃ (a : Quic.StreamDropRx.X86_64.Invocation (dropOS os)) (t : Cpu), publicKey a.input = key ∧
    Quic.StreamDropRx.X86_64.Loaded a.caller a ∧ Quic.StreamDropRx.X86_64.run a.caller a es t

theorem DropHistory.unique {x y : StreamDropRx.Registered.Public} {es fs : List Event}
    (u : DropHistory os x es) (v : DropHistory os y fs) (eq : x = y) : es = fs := by
  obtain ⟨a,t,rfl,h,r⟩ := u
  obtain ⟨b,w,rfl,j,g⟩ := v
  exact Quic.StreamDropRx.X86_64.public_trace (dropOS os) a.caller a es t b.caller b fs w h r j g eq

variable {es : List Event}

abbrev FinishedDrop (a : Invocation os) (s : Cpu) (q : InputAt a s) (es : List Event) (t : Cpu) :=
  Quic.StreamDropRx.X86_64.Behavior (dropCall a s q) t es

theorem dropRoute (e : Loaded load a) (lease : DropLease a) (k : Dropping a s)
    (q : InputAt a s) (done : FinishedDrop a s q es t) :
    Route engine os.profile a.b (children a) [.drop es] s t := by
  have entry := dropReady e lease k q
  have coords := dropCoords e k q
  have ret := dropReturn e.located e.link e.incoming.1
  have ran := Quic.StreamDropRx.X86_64.as_run entry done
  have steps := done.checked.steps
  have pc := ran.2
  rw [coords] at steps
  have endPc : t.rip = a.b.dropResume os.profile := by
    rw [ret]
    cases os <;> exact pc
  have start : (dropCall a s q).initial = s := by cases os <;> rfl
  rw [start] at steps
  apply Route.call .drop (congrArg some k.pc)
  · cases os <;> exact ⟨es,steps,endPc⟩
  · refine ⟨dropOS os,dropCall a s q,es,rfl,start,coords,?_,?_,entry,ran,
      Quic.StreamDropRx.X86_64.implements (dropOS os)⟩
    all_goals cases os <;> rfl
  · intro u hu
    obtain ⟨xs,path,last⟩ := (show dropRun a s u from hu)
    have geo := dropGeometry e.geometry
    cases os
    · exact (Quic.StreamDropRx.X86_64.first_return_unique (os := .linux) geo steps path endPc last).2
    · exact (Quic.StreamDropRx.X86_64.first_return_unique (os := .windows) geo steps path endPc last).2
    · exact (Quic.StreamDropRx.X86_64.first_return_unique (os := .macos) geo steps path endPc last).2

theorem dropExecute (e : Loaded load a) (lease : DropLease a) (k : Dropping a s)
    (o : Owned a.input) (active : accepted (resolved a.input) (conn a.input) a.input.size) :
    ∃ t es, Route engine os.profile a.b (children a) [.drop es] s t ∧
      DropHistory os (dropKey os.profile o) es ∧
      es.length ≤ 32 + 2424 * o.rx.length ∧
      Outcome a.input o (view (bytes t.mem) a.b.state) ∧
      ∃ q : InputAt a s, FinishedDrop a s q es t := by
  obtain ⟨q,key,rx,result⟩ := dropGrant e k o active
  let child := dropCall a s q
  have entry := dropReady e lease k q
  obtain ⟨es,t,done⟩ := Quic.StreamDropRx.X86_64.witness entry
  have ran := Quic.StreamDropRx.X86_64.as_run entry done
  refine ⟨t,es,dropRoute e lease k q done,⟨child,t,?_,entry,ran⟩,?_,result ?_,q,done⟩
  · cases os <;> exact key
  · rw [← rx]
    cases os <;> exact done.bound
  · have state : a.b.state = (dropArgs a s).state := by rw [coordinates e k]; rfl
    rw [state]
    have reference := Quic.StreamDropRx.X86_64.reference_result (dropOS os) child.caller child es t entry ran
    obtain ⟨heap,lo,hi,kept,_⟩ := Quic.StreamDropRx.X86_64.ownership (dropOS os) child.caller child es t entry ran
    cases os <;> exact ⟨reference,heap,lo,hi,kept⟩

end Quic.OnResetStream.X86_64
