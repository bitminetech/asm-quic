import Proofs.QuicOnStopSendingRISCV64Ready


noncomputable section
namespace Quic.OnStopSending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStopSending.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.StreamDrop.Registered (publicKey offsetWord stateBytes)

def DropHistory (key : StreamDrop.Registered.Public) (es : List Event) : Prop :=
  ∃ (mem : Bytes) (p : StreamDrop.Registered.Buffers) (q : StreamDrop.Registered.Input mem p),
    publicKey q = key ∧
    Quic.StreamDrop.RISCV64.FullTrace p (offsetWord mem p) q.heap q.offsets q.receive
      (StreamDrop.receiveDone (stateBytes mem p) (offsetWord mem p)) es

theorem DropHistory.unique {x y : StreamDrop.Registered.Public} {es fs : List Event}
    (u : DropHistory x es) (v : DropHistory y fs) (eq : x = y) : es = fs := by
  obtain ⟨m,b,q,rfl,u⟩ := u
  obtain ⟨n,c,r,rfl,v⟩ := v
  exact Quic.StreamDrop.RISCV64.sameShape q r eq u v

variable {es : List Event}

abbrev FinishedDrop (a : Invocation) (s : RAMMachine) (q : InputAt a s) (es : List Event) (t : RAMMachine) :=
  Quic.StreamDrop.RISCV64.Completed (dropCall a s q).caller (dropCall a s q) es t

theorem dropRoute (e : Loaded load a) (lease : DropLease a) (k : Dropping a s)
    (q : InputAt a s) (done : FinishedDrop a s q es t) :
    Route engine .linuxRV a.b (children a) [.drop es] s t := by
  have entry := dropReady e lease k q
  have coords := dropCoords e k q
  have ret := dropReturn e.located e.link e.incoming.1
  have acc := (dropFacts e lease k).1
  have steps := done.path.2.1
  have pc := done.path.2.2
  rw [coords] at steps
  have endPc : t.regs.get? .PC = some (a.b.dropResume .linuxRV) := by
    rw [ret]
    exact pc
  have start : (dropCall a s q).initial = s := by rfl
  rw [start] at steps
  apply Route.call .drop k.pc
  · exact ⟨es,steps,endPc⟩
  · refine ⟨dropCall a s q,es,rfl,start,coords,rfl,rfl,rfl,entry,done.path,
      Quic.StreamDrop.RISCV64.implements⟩

  · intro u hu
    obtain ⟨xs,path,last⟩ := (show dropRun a s u from hu)
    exact (Quic.StreamDrop.RISCV64.complete_unique acc.layout
      acc.dispatch.room steps path endPc last).2

theorem dropExecute (e : Loaded load a) (lease : DropLease a) (k : Dropping a s)
    (o : Owned a.input) (active : process (resolved a.input)) :
    ∃ t es, Route engine .linuxRV a.b (children a) [.drop es] s t ∧
      DropHistory (dropKey .linuxRV o) es ∧
      es.length ≤ 96 + 2424 * (o.tx.length + o.rx.length) ∧
      Outcome a.input o (view (mappedBytesView a.physical t) a.b.state) ∧
      ∃ q : InputAt a s, FinishedDrop a s q es t := by
  obtain ⟨q,key,tx,rx,result⟩ := dropGrant e k o active
  obtain ⟨es,t,done⟩ := Quic.StreamDrop.RISCV64.total (dropReady e lease k q)
  refine ⟨t,es,dropRoute e lease k q done,⟨_,_,q,key,?_⟩,?_,result ?_,q,done⟩
  · exact done.trace
  · rw [← tx,← rx]
    exact done.bound
  · have state : a.b.state = (dropArgs a s).state := by rw [coordinates e k]; rfl
    rw [state]
    exact done.result

end Quic.OnStopSending.RISCV64
