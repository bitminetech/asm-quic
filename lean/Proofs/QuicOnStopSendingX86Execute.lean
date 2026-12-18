import Proofs.QuicOnStopSendingX86Ready


namespace Quic.OnStopSending.X86_64

open X86
open Quic.Baseline Quic.OnStopSending.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.StreamDrop.Registered (publicKey offsetWord stateBytes)

def DropHistory (os : OS) (key : StreamDrop.Registered.Public) (es : List Event) : Prop :=
  ∃ (mem : Bytes) (p : StreamDrop.Registered.Buffers) (q : StreamDrop.Registered.Input mem p),
    publicKey q = key ∧
    Quic.StreamDrop.X86_64.FullTrace (dropOS os) p (offsetWord mem p) q.heap q.offsets q.receive
      (StreamDrop.receiveDone (stateBytes mem p) (offsetWord mem p)) es

theorem DropHistory.unique {x y : StreamDrop.Registered.Public} {es fs : List Event}
    (u : DropHistory os x es) (v : DropHistory os y fs) (eq : x = y) : es = fs := by
  obtain ⟨m,b,q,rfl,u⟩ := u
  obtain ⟨n,c,r,rfl,v⟩ := v
  exact Quic.StreamDrop.X86_64.sameShape q r eq u v

variable {es : List Event}

abbrev FinishedDrop (a : Invocation os) (s : Cpu) (q : InputAt a s) (es : List Event) (t : Cpu) :=
  Quic.StreamDrop.X86_64.Completed (dropCall a s q).caller (dropCall a s q) es t

theorem dropRoute (e : Loaded load a) (lease : DropLease a) (k : Dropping a s)
    (q : InputAt a s) (done : FinishedDrop a s q es t) :
    Route engine os.profile a.b (children a) [.drop es] s t := by
  have entry := dropReady e lease k q
  have coords := dropCoords e k q
  have ret := dropReturn e.located e.link e.incoming.1
  have acc := (dropFacts e lease k).1
  have steps := done.path.1
  have pc := done.path.2
  rw [coords] at steps
  have endPc : t.rip = a.b.dropResume os.profile := by
    rw [ret]
    cases os <;> exact pc
  have start : (dropCall a s q).initial = s := by cases os <;> rfl
  rw [start] at steps
  apply Route.call .drop (congrArg some k.pc)
  · cases os <;> exact ⟨es,steps,endPc⟩
  · refine ⟨dropOS os,dropCall a s q,es,rfl,start,coords,?_,?_,entry,done.path,
      Quic.StreamDrop.X86_64.implements (dropOS os)⟩
    all_goals cases os <;> rfl
  · intro u hu
    obtain ⟨xs,path,last⟩ := (show dropRun a s u from hu)
    cases os
    · exact (Quic.StreamDrop.X86_64.complete_unique (os := .linux) acc.layout
        acc.dispatch.room steps path endPc last).2
    · exact (Quic.StreamDrop.X86_64.complete_unique (os := .windows) acc.layout
        acc.dispatch.room steps path endPc last).2
    · exact (Quic.StreamDrop.X86_64.complete_unique (os := .macos) acc.layout
        acc.dispatch.room steps path endPc last).2

theorem dropExecute (e : Loaded load a) (lease : DropLease a) (k : Dropping a s)
    (o : Owned a.input) (active : process (resolved a.input)) :
    ∃ t es, Route engine os.profile a.b (children a) [.drop es] s t ∧
      DropHistory os (dropKey os.profile o) es ∧
      es.length ≤ 96 + 2424 * (o.tx.length + o.rx.length) ∧
      Outcome a.input o (view (bytes t.mem) a.b.state) ∧
      ∃ q : InputAt a s, FinishedDrop a s q es t := by
  obtain ⟨q,key,tx,rx,result⟩ := dropGrant e k o active
  obtain ⟨es,t,done⟩ := Quic.StreamDrop.X86_64.total (dropReady e lease k q)
  refine ⟨t,es,dropRoute e lease k q done,⟨_,_,q,key,?_⟩,?_,result ?_,q,done⟩
  · cases os <;> exact done.trace
  · rw [← tx,← rx]
    cases os <;> exact done.bound
  · have state : a.b.state = (dropArgs a s).state := by rw [coordinates e k]; rfl
    rw [state]
    cases os <;> exact done.result

end Quic.OnStopSending.X86_64
