import Expected.QuicStreamTellRISCV64ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellRISCV64ReleaseInput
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

theorem notChildReg {r : Register} (hr : ¬ platformReg r) :
    ¬ Quic.StreamFree.RISCV64.duringCall r := by
  intro h
  apply hr
  rcases h with tmp|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases tmp with tmp|tmp
    · exact .inl (.inl tmp)
    · exact .inl (.inr (.inl tmp))
  all_goals right; simp

namespace AtRelease
variable (k : AtRelease a m slots s) (e : Loaded l a)
    (input : Resources (bytes a s) (releaseBuffers a deps s))
include k e

theorem present : ∀ r ∈ [.x2,.x8,.x9,.x10,.x11,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27],
    (s.regs.get? r).isSome := by
  intro r hit
  by_cases sp : r = .x2
  · subst r
    rw [show s.regs.get? .x2 = some _ from k.launched.sp]
    rfl
  by_cases arena : r = .x10
  · subst r;rw [k.arena];rfl
  by_cases arg : r = .x11
  · subst r;rw [k.arg];rfl
  have ok : r ∈ [.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27] := by
    simpa only [List.mem_cons,sp,arena,arg,false_or] using hit
  exact k.launched.frame.present r ok (e.registers r ok)

theorem lift {u} (fr : Quic.StreamFree.RISCV64.CallFrame (destructor a deps s input) u) :
    PlatformFrame a u := by
  have f := k.launched.frame.platform
  exact ⟨fun j hj => (f.regs j hj).trans (fr.regs j (notChildReg hj)),
    fun j hj => (f.ram j hj).trans (fr.ram j hj),fun j hj => fr.retains j (f.retains j hj)⟩

theorem canLoad {v n} (hit : Quic.StreamFree.RISCV64.canRead (releaseBuffers a deps s) v n) :
    canRead a.b v n := by
  rw [k.args e] at hit
  refine ⟨.inr (.inr hit.1),hit.2.1,?_⟩
  rcases hit.2.2 with state|arg|stack
  · exact .inl state
  · exact .inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (subinside e.geometry.offsetCell arg))))
  · exact .inr (.inr (.inr (subinside (Geometry.scratchStack _ _)
      (subinside (releaseStack .linuxRV a.b a.calls deps) stack))))

theorem canStore {v n} (hit : Quic.StreamFree.RISCV64.canWrite (releaseBuffers a deps s) v n) :
    canWrite a.b v n := by
  rw [k.args e] at hit
  exact ⟨.inr (.inr hit.1),hit.2.1,hit.2.2.imp_right (fun h => .inr (.inr
    (subinside (releaseWrite .linuxRV a.b a.calls deps) h)))⟩

theorem fetchCode (z : ReleaseImage a deps) :
    StreamFree.Registered.readsImage (mappedRead a.physical s) (a.calls (releaseSite .linuxRV)).actualEntry
      (StreamFree.Registered.fetchImage .linuxRV) ∧
    ∀ i < Quic.HeapFree.RISCV64.imageBytes.length,
      mappedRead a.physical s (deps.send.actualEntry + BitVec.ofNat 64 i) =
        Quic.HeapFree.RISCV64.imageBytes[i]! := by
  rw [releaseTarget e.located]
  have eq (r) (hr : r ∈ (releaseArgs .linuxRV a.b a.calls deps).images .linuxRV)
      (i) (hi : i < r.size) : mappedRead a.physical s (r.base + BitVec.ofNat 64 i) =
        mappedRead a.physical a.initial (r.base + BitVec.ofNat 64 i) := by
    have pos := offset_in (z.span.valid _ hr) (a := r.base) (w := r.size)
      ⟨Nat.le_refl _,Nat.le_refl _⟩ hi
    exact congrArg (fun x => x.getD 0) (k.launched.frame.ram _ (z.protectedCode _ hr _ pos)).symm
  constructor
  · exact fun i hi => (eq _ List.mem_cons_self i hi).trans (z.wrapper i hi)
  · exact fun i hi => (eq _ (List.mem_cons_of_mem _ List.mem_cons_self) i hi).trans (z.callee i hi)

end AtRelease
end Quic.StreamTell.RISCV64
