import Expected.QuicStreamTellRISCV64ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellRISCV64ReleaseFrame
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

theorem AtRelease.granted (k : AtRelease a m slots s) (e : Loaded l a)
    (z : ReleaseImage a deps) (input : Resources (bytes a s) (releaseBuffers a deps s)) :
    Quic.StreamFree.RISCV64.Loaded (a.calls (releaseSite .linuxRV)) (destructor a deps s input) := by
  have g := e.geometry
  have f := k.launched.frame.platform
  have base := releaseTarget e.located
  let c := destructor a deps s input
  have eq : Quic.StreamFree.RISCV64.buffers c = releaseArgs .linuxRV a.b a.calls deps := k.args e deps
  have incoming := @Located.releaseLinked .linuxRV a.b l a.calls deps (mappedRead a.physical s)
    (fun v n => ∀ i < n, (releaseMapping a s).executable (v + BitVec.ofNat 64 i)) e.located e.link e.incoming.1 g (f.linked e) (fun _ _ _ _ _ => trivial)
  have lift : ∀ u, Quic.StreamFree.RISCV64.CallFrame c u → PlatformFrame a u :=
    fun _ h => k.lift e input h
  have out : Quic.StreamFree.RISCV64.lookupOutput c = lookupAt a := by
    unfold Quic.StreamFree.RISCV64.lookupOutput
    rw [eq];rfl
  have protect : Quic.StreamFree.RISCV64.protectedExceptOutput c = outsideLookup a := by
    unfold Quic.StreamFree.RISCV64.protectedExceptOutput
    rw [out];rfl
  have scope : Quic.StreamFree.RISCV64.lookupScope c = lookupAccess a deps := by
    unfold Quic.StreamFree.RISCV64.lookupScope
    rw [eq];rfl
  have live := e.live s f
  have code := k.fetchCode e z
  have link : s.regs.get? .x1 = some (continuation (a.calls (releaseSite .linuxRV))) :=
    k.launched.link.trans (congrArg some (resume_eq e .release))
  change Quic.StreamFree.RISCV64.Loaded _ c
  refine ⟨rfl,k.launched.pc.trans (congrArg some base.symm),link,k.present e,z.span.linked,
    by rw [eq];exact incoming,by rw [eq];exact z.span.geometry g e.incoming.1 e.located e.link,
    by rw [eq];exact g.nested_aligned,⟨by rw [base];exact z.wrapperAligned,z.calleeAligned⟩,
    ?_,code.1,code.2,by rw [eq];exact z.protectedCode,
    fun u h => (e.live _ (lift u h)).2.2.2,fun u h => e.translation _ (lift u h).regs,
    ?_,fun u h => z.calleeFetch _ (lift u h),
    fun v w n hit => e.writeInjective v w n (k.canStore e (deps := deps) hit),
    fun v n hit => e.writeLinear v n (k.canStore e (deps := deps) hit),
    fun v n hit => e.writesApart v n (k.canStore e (deps := deps) hit),
    ?_,
    fun u h v n hit => e.stores u (lift u h) v n (k.canStore e (deps := deps) hit),
    ?_,?_,?_,live.1,live.2.1,live.2.2.1,z.connAligned,fun u h => z.connFetch _ (lift u h),
    z.indexAligned,fun u h => z.indexFetch _ (lift u h),z.slotAligned,
    fun u h => z.slotFetch _ (lift u h)⟩
  · rw [StreamFree.Registered.continuation,e.located.call e.link e.incoming.1]
    exact addEven _ _ e.aligned (by decide +kernel)
  · rw [base]
    exact fun u h => z.wrapperFetch _ (lift u h)
  · intro u h v n hit
    have rd := e.reads u (lift u h) v n (k.canLoad e (deps := deps) hit)
    rcases hit.1 with rfl|rfl <;> exact rd
  · rw [protect,scope]
    exact fun u h => z.lookup _ (lift u h)
  · rw [protect]
    exact fun u h => z.word _ (lift u h)
  · rw [out]
    exact fun u h => z.store _ (lift u h)

end Quic.StreamTell.RISCV64
