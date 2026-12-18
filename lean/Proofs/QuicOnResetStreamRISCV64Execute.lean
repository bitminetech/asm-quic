import Proofs.QuicOnResetStreamRISCV64Ready


noncomputable section
namespace Quic.OnResetStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.StreamDropRx.Registered (publicKey offsetWord stateBytes)

def DropHistory (key : StreamDropRx.Registered.Public) (es : List Event) : Prop :=
  ∃ (a : Quic.StreamDropRx.RISCV64.Invocation) (t : RAMMachine), publicKey a.input = key ∧
    Quic.StreamDropRx.RISCV64.Loaded a.caller a ∧ Quic.StreamDropRx.RISCV64.run a.caller a es (a,t)

theorem DropHistory.unique {x y : StreamDropRx.Registered.Public} {es fs : List Event}
    (u : DropHistory x es) (v : DropHistory y fs) (eq : x = y) : es = fs := by
  obtain ⟨a,t,rfl,h,r⟩ := u
  obtain ⟨b,w,rfl,j,g⟩ := v
  exact Quic.StreamDropRx.RISCV64.public_trace a.caller a es (a,t) b.caller b fs (b,w) h r j g eq

variable {es : List Event}

abbrev FinishedDrop (a : Invocation) (s : RAMMachine) (q : InputAt a s) (es : List Event) (t : RAMMachine) :=
  Quic.StreamDropRx.RISCV64.Behavior (dropCall a s q) t es

theorem dropRoute (e : Loaded load a) (lease : DropLease a) (k : Dropping a s)
    (q : InputAt a s) (done : FinishedDrop a s q es t) :
    Route engine .linuxRV a.b (children a) [.drop es] s t := by
  have entry := dropReady e lease k q
  have coords := dropCoords e k q
  have ret := dropReturn e.located e.link e.incoming.1
  have ran := Quic.StreamDropRx.RISCV64.as_run entry done
  have steps := done.checked.steps
  have pc := ran.2.2
  rw [coords] at steps
  have endPc : t.regs.get? .PC = some (a.b.dropResume .linuxRV) := by
    rw [ret]
    exact pc
  have start : (dropCall a s q).initial = s := by rfl
  rw [start] at steps
  apply Route.call .drop k.pc
  · exact ⟨es,steps,endPc⟩
  · refine ⟨dropCall a s q,es,rfl,start,coords,rfl,rfl,rfl,entry,ran,
      Quic.StreamDropRx.RISCV64.implements⟩

  · intro u hu
    obtain ⟨xs,path,last⟩ := (show dropRun a s u from hu)
    have geo := dropGeometry e.geometry
    exact (Quic.StreamDropRx.RISCV64.first_return_unique geo steps path endPc last).2

theorem dropExecute (e : Loaded load a) (lease : DropLease a) (k : Dropping a s)
    (o : Owned a.input) (active : accepted (resolved a.input) (conn a.input) a.input.size) :
    ∃ t es, Route engine .linuxRV a.b (children a) [.drop es] s t ∧
      DropHistory (dropKey .linuxRV o) es ∧
      es.length ≤ 32 + 2424 * o.rx.length ∧
      Outcome a.input o (view (mappedBytesView a.physical t) a.b.state) ∧
      ∃ q : InputAt a s, FinishedDrop a s q es t := by
  obtain ⟨q,key,rx,result⟩ := dropGrant e k o active
  let child := dropCall a s q
  have entry := dropReady e lease k q
  obtain ⟨es,t,done⟩ := Quic.StreamDropRx.RISCV64.witness entry
  have ran := Quic.StreamDropRx.RISCV64.as_run entry done
  refine ⟨t,es,dropRoute e lease k q done,⟨child,t,?_,entry,ran⟩,?_,result ?_,q,done⟩
  · exact key
  · rw [← rx]
    exact done.bound
  · have state : a.b.state = (dropArgs a s).state := by rw [coordinates e k]; rfl
    rw [state]
    have reference := Quic.StreamDropRx.RISCV64.reference_result child.caller child es (child,t) entry ran
    obtain ⟨heap,lo,hi,kept,_⟩ := Quic.StreamDropRx.RISCV64.ownership child.caller child es (child,t) entry ran
    exact ⟨reference,heap,lo,hi,kept⟩

end Quic.OnResetStream.RISCV64
