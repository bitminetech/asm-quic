import Proofs.QuicStreamTellRISCV64Finish
import Expected.QuicStreamTellRISCV64ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellRISCV64ReleaseExit
import Proofs.QuicStreamTellRISCV64Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : RAMMachine} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load .linuxRV} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children RAMMachine}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (Resources)

variable {deps : Dependencies .linuxRV}

theorem releasedBack (e : Loaded l a) (act : Active l a s (callOffset .release)) :
    let u := callStep l.actualEntry (callOffset .release) (a.b.child .release) s
    AtRelease a m slots u → Released a deps m slots tx xs u t → AtOne l a t := by
  intro u k done
  have pc := done.pc
  have link : resume a.b .release = continuation (a.calls (releaseSite .linuxRV)) := resume_eq e _
  rw [← link] at pc
  have f := k.launched.frame
  have frame : CallFrame a t := by
    refine ⟨fun j hj => (f.regs j hj).trans (done.regs j (fun bad => notChildReg hj (.inl bad))),
      fun i hi => (f.ram i hi).trans (done.ram i hi),
      fun i hi => done.retains i (f.retains i hi),?_⟩
    intro j mem first
    have present := f.present j mem first
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rw [← done.regs _ (by simp [Quic.StreamFree.RISCV64.volatileReg,ScratchRegister])] <;>
      exact present
  rw [resume,e.located.entry] at pc
  have keep {n : Nat} {v : Address} (h : HasWord s n v)
      (ok : ¬ Quic.StreamFree.RISCV64.volatileReg (xreg n)) (diff : xreg n ≠ xreg 1) :
      HasWord t n v := by
    have before : HasWord u n v := h.callKeep diff
    unfold HasWord at *
    rw [← done.regs _ ok]
    exact before
  exact ⟨⟨pc,frame⟩,keep act.sp (by simp [xreg,Quic.StreamFree.RISCV64.volatileReg,ScratchRegister]) (by decide),
    keep act.freed (by simp [xreg,Quic.StreamFree.RISCV64.volatileReg,ScratchRegister]) (by decide)⟩

def retirementLog (a : Invocation) (deps : Dependencies .linuxRV) (rest : Children RAMMachine) (es : ReleaseLog) :
    List (Observation (releaseChildren a deps rest).Log) :=
  (destructSetupLog a.b).map Observation.step ++
    ([.step (callEvent a.b .release)] ++
      ([.nested .release (.inl es)] ++ (finishOneLog a.b).map Observation.step))

theorem runRelease (e : Loaded l a) (z : ReleaseImage a deps) (rest : Children RAMMachine)
    (act : Active l a s releasePC)
    (bank : Installed .linuxRV a.b m (bytes a s) (staged a))
    (ok : ReleaseReady a.b initial m start q state tx top) :
    let es := destructorTrace (releaseKey .linuxRV a.b a.calls deps tx state.queue top)
    ∃ t dst, Route engine .linuxRV a.b (releaseChildren a deps rest) (retirementLog a deps rest es) s t ∧
      es.length ≤ destructorBudget a.b tx state.queue ∧
      Retired a.b (localBytes a.b m) (localBytes a.b dst) tx state.queue ∧
      PublishedList a.b initial dst start q {state with freed := true} ∧
      restores a t ∧ HasWord t 10 0 ∧ Flagged .linuxRV a.b dst (bytes a t) true := by
  intro es
  obtain ⟨v,setup,next,stored,arena,arg⟩ := setupDestructor e act bank
  obtain ⟨path,launched⟩ := launch .release e next stored z.wrapperAligned
  let u := callStep l.actualEntry (callOffset .release) (a.b.child .release) v
  have k : AtRelease a m (staged a) u :=
    ⟨launched,arena.callKeep (by decide),arg.callKeep (by decide)⟩
  obtain ⟨w,run,bound,done⟩ := k.run e z ok rest
  have ready := releasedBack e next k done
  obtain ⟨t,last,abi,status,out⟩ := throughOne e (releaseChildren a deps rest) ready done.bank
  exact ⟨t,_,(Route.block setup (destructSetupScope e)).append
    ((Route.block path (callScope e .release)).append (run.append last)),bound,done.result,
    ok.list.retired e.geometry _,abi,status,out⟩

end Quic.StreamTell.RISCV64
