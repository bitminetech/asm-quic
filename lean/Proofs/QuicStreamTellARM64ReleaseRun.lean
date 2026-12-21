import Proofs.QuicStreamTellReleaseFacts
import Proofs.QuicStreamFreeARM64
import Expected.QuicStreamTellARM64ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellARM64ReleaseGrant
import Proofs.QuicStreamTellARM64Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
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

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Arm64.State} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children Arm64.State}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (Resources)
open Quic.StreamAdvance.ARM64 (MemoryFrame bytes_address)

variable {deps : Dependencies os.profile}

open Quic.StreamFree.Registered (operations publicKey Completed)

noncomputable def destructorTrace (key : StreamFree.Registered.Public) : ReleaseLog :=
  (operations key).flatMap (Quic.StreamFree.ARM64.trace key)

structure Released (a : Invocation os) (deps : Dependencies os.profile) (m : Bytes)
    (slots : List (Nat × Address)) (tx : List Nat) (xs : List Segment)
    (s t : Arm64.State) : Prop where
  result : Retired a.b (localBytes a.b m) (localBytes a.b (retired a.b m (bytes t.mem))) tx xs
  bank : Installed os.profile a.b (retired a.b m (bytes t.mem)) (bytes t.mem) slots
  pc : t.pc = (continuation (a.calls (releaseSite os.profile)))
  frame : Framed a t
  sp : t.sp = s.sp
  live : t.status = .Running
  regs : ∀ r : BitVec 5, 18 ≤ r.toNat → t.regs.read r = s.regs.read r
  ambient : t.vregs = s.vregs

theorem AtRelease.run (k : AtRelease a m slots s) (e : Loaded l a) (z : ReleaseImage a deps)
    (ok : ReleaseReady a.b initial m start q state tx top) (rest : Children Arm64.State) :
    let es := destructorTrace (releaseKey os.profile a.b a.calls deps tx state.queue top)
    ∃ t, Route engine os.profile a.b (releaseChildren a deps rest)
      [.nested .release (.inl es)] s t ∧
      es.length ≤ destructorBudget a.b tx state.queue ∧ Released a deps m slots tx state.queue s t := by
  intro es
  obtain ⟨input,key⟩ := k.input e ok deps
  let c := destructor a deps s input
  let load := (releaseLoad os (a.calls (releaseSite os.profile)))
  have ready := k.granted e z input
  obtain ⟨t,done,out,final⟩ := destructorTotal (Quic.StreamFree.ARM64.refinement (releaseOS os)) (load := load) (a := c) ready
  have endRun : Completed (Quic.StreamFree.ARM64.machine (releaseOS os)).model load c es t := by
    change Completed _ _ _ (destructorTrace (publicKey input)) _ at done
    rw [key] at done
    exact done
  have abi := endRun.abi
  have wit : releaseWitness a deps s t es :=
    ⟨c,rfl,rfl,rfl,ready,endRun.ran,endRun.calls⟩
  have args := k.args e deps
  have raw : StreamFree.Registered.Runs Quic.StreamFree.ARM64.engine os.profile (releaseArgs os.profile a.b a.calls deps) s es t := by
    rw [← args]
    cases os <;> exact endRun.ran
  have guard : ∀ v : Address, StreamFree.Registered.untouched os.profile (releaseArgs os.profile a.b a.calls deps) v →
      (bytes t.mem) v.toNat = (bytes s.mem) v.toNat := by
    rw [← args]
    cases os <;> exact endRun.preserve
  have unique : ∀ u, releaseRun a deps s u → t = u := by
    rintro u ⟨ys,other⟩
    exact (StreamFree.Registered.Path.first_return (z.span.geometry e.geometry e.incoming.1 e.located e.link)
      Quic.StreamFree.ARM64.deterministic raw.1 other.1 raw.2 other.2).2
  have bank := k.launched.bank.retired e.geometry guard
  have pc : t.pc = (continuation (a.calls (releaseSite os.profile))) :=
    Option.some.inj raw.2
  have frame : Framed a t := by
    change Quic.StreamFree.ARM64.Done c out t at final
    apply k.launched.frame.extend
    refine ⟨?_,MemoryFrame.perm final.frame,MemoryFrame.readable final.frame⟩
    intro v away
    have eq := guard v ⟨fun hit => away (.inl hit),
      fun hit => away (.inr (.inr (.inr (submem (releaseWrite _ _ _ _) hit))))⟩
    exact congrArg UInt8.toBitVec ((bytes_address t.mem _).symm.trans (eq.trans (bytes_address s.mem _)))
  exact ⟨t,.call .release (Call.release.present _) (congrArg some k.launched.pc)
    ⟨es,raw⟩ wit unique,destructorBound key endRun.bound,
    destructorResult (u := (bytes t.mem)) k.launched.bank e.geometry key endRun.result,
    bank.forget (fun _ hit => List.mem_cons_of_mem _ hit),pc,
    frame,abi.2.1,abi.2.2.1,abi.2.2.2.2.2.2.1,abi.2.2.2.1⟩

end Quic.StreamTell.ARM64
