import Proofs.QuicFramesOutAppReturn
import Proofs.QuicAppFramesRISCV64Complete
noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {layout : WriterMap .linuxRV}

theorem runForFramesOut (e : Loaded l a) (img : Images a layout ring) :
    ∃ xs t, Complete a img xs t ∧ Retained a.b (bytes a t) (answer a.b (bytes a a.initial)) := by
  obtain ⟨v,m,beg,atIndex,data,early⟩ := openStreams e img
  obtain ⟨u,out,xs,run,seen,bound,active,bank,done⟩ :=
    walkStreams e img.index img.writer (fun _ h => h) e.geometry.unique data atIndex
  obtain ⟨r,path,ready,code,reply⟩ := reportExit e (children img) active bank
  obtain ⟨t,last,abi,value,mem⟩ := epilogue e ready (children img) code
  obtain ⟨delivered,keep⟩ := done.delivery e.geometry bank
    (u := (bytes a t)) (by rw [mem];exact reply)
  have kept := done.retained e.geometry bank
    (u := (bytes a t)) (by rw [mem];exact reply)
  have route : Route engine .linuxRV a.b (children img) (fullLog a ring xs) a.initial t :=
    .append beg (.append (embedRoute img run) (.append path last))
  obtain ⟨first,unique⟩ := route.complete e.geometry.separate deterministic abi.1
  refine ⟨xs,t,⟨route,?_,seen,abi,value,delivered,keep,first,unique⟩,kept⟩
  have tail : cost (chargeLog .linuxRV) (exitLog a) ≤ 40 := by
    rw [exitLog,costAppend,costSteps,costSteps]
    exact Nat.le_of_ble_eq_true rfl
  rw [fullLog,costAppend,costAppend,costRelabel embed (streamCharge .linuxRV) _ (fun _ => rfl),budget]
  omega

end Quic.AppFrames.RISCV64
