import Proofs.QuicRecordGoneSpaceValue
import Proofs.QuicDiscardSpaceARM64SpaceChild
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

variable {d : Children l} {es : List Space.Registered.TraceEvent}

def spaceResult (a : Invocation os) := BitVec.ofNat 64 (DropSpaceRecords.spaceOffset (space a).toNat)

def pnKey (a : Invocation os) : Space.Registered.Public :=
  let p := buffers a
  ⟨childEntry p .space,p.selector,p.arg os.profile,p.childSP os.profile,
    linkPC p .space⟩

def pnTrace (a : Invocation os) := Space.Registered.trace os.profile (pnKey a)

structure SpaceEvidence (a : Invocation os) (s t : State) : Prop where
  success : reg t 0 = 0
  pc : t.pc = linkPC (buffers a) .space
  sp : t.sp = s.sp
  live : t.status = .Running
  keeps : ∀ i : BitVec 5, i ≠ 0 → i ≠ 2 →
    t.regs.read i = s.regs.read i
  ambient : Space.ARM64.ambient t = Space.ARM64.ambient s
  mem : t.mem = s.mem.write64 ((buffers a).arg os.profile) (spaceResult a)

theorem SpaceRun.evidence (run : SpaceRun (d.load .space) s es t) (e : Loaded l a)
    (h : SpaceStart a s) :
    SpaceEvidence a s t ∧ es = pnTrace a ∧ es.length ≤ 7 ∧
      Space.Registered.Footprint os.profile (pnKey a) := by
  let p := buffers a
  have bound := bound_calls e d
  let m := Space.ARM64.registered (spaceOS os)
  let f := spaceLoad (d.load .space)
  have proof := space_equal os
  have abi := proof.callingConvention.2 f s es t run.1 run.2
  have mem := (proof.referenceOutput f s es t run.1 run.2).1
  have trace := proof.publicControlAndAddresses.1 f s es t run.1 run.2
  have footprint := proof.memoryBounds f s es t run.1 run.2
  have publicKey : m.publicKey f s = pnKey a := by
    have sp : s.sp = p.childSP os.profile := by rw [child_sp]; exact h.sp
    have ret : f.actualCall + 4 = linkPC p .space :=
      (space_link _).trans (continuation_eq bound .space)
    have dest : f.actualEntry = childEntry p .space :=
      (space_entry _).trans (destination bound .space)
    unfold pnKey
    change Space.Registered.Public.mk f.actualEntry (Space.ARM64.inputPtr s) (Space.ARM64.outputPtr s) s.sp
      (f.actualCall + 4) = _
    rw [dest,sp,ret,show Space.ARM64.inputPtr s = _ from h.arg,show Space.ARM64.outputPtr s = _ from h.out]
  have host : (spaceOS os).profile = os.profile := by cases os <;> rfl
  have success : reg t 0 = 0 := Option.some.inj (proof.referenceStatus f s es t run.1 run.2)
  refine ⟨⟨success,abi.1.trans ((space_link _).trans (continuation_eq bound .space)),abi.2.1,
    abi.2.2.1,abi.2.2.2.1,abi.2.2.2.2,?_⟩,?_,?_,?_⟩
  · have out : Space.ARM64.outputPtr s = _ := h.out
    change t.mem = s.mem.write64 (Space.ARM64.outputPtr s) (Space.Registered.result (Space.ARM64.input s)) at mem
    rw [out,h.index e,Quic.RecordGone.Registered.space_value] at mem
    exact mem
  · unfold pnTrace
    rw [← publicKey,← host]
    exact trace
  · rw [run.2.1];decide
  · rw [← publicKey,← host]
    exact footprint

end Quic.DiscardSpace.Machine.ARM64
