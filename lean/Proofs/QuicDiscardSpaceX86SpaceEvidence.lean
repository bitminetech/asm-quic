import Proofs.QuicRecordGoneSpaceValue
import Proofs.QuicDiscardSpaceX86SpaceChild
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)

variable {d : Children l} {es : List Space.Registered.TraceEvent}

def spaceResult (a : Invocation os) := BitVec.ofNat 64 (DropSpaceRecords.spaceOffset (space a).toNat)

def pnKey (a : Invocation os) : Space.Registered.Public :=
  let p := buffers a
  ⟨childEntry p .space,p.selector,p.arg os.profile,p.childSP os.profile,
    linkPC p .space⟩

def pnTrace (a : Invocation os) := Space.Registered.trace os.profile (pnKey a)

structure SpaceEvidence (a : Invocation os) (s t : Cpu) : Prop where
  success : t.regs.rax = 0
  pc : t.rip = linkPC (buffers a) .space
  sp : t.regs.rsp = s.regs.rsp + 8
  live : t.ms = none
  keeps : Space.X86_64.nonvolatile t = Space.X86_64.nonvolatile s
  ambient : Space.X86_64.ambient t = Space.X86_64.ambient s
  mem : t.mem = s.mem.writeSize .q ((buffers a).arg os.profile) (spaceResult a)

theorem SpaceRun.evidence (run : SpaceRun (d.load .space) s es t) (e : Loaded l a)
    (h : SpaceStart a s) :
    SpaceEvidence a s t ∧ es = pnTrace a ∧ es.length ≤ 7 ∧
      Space.Registered.Footprint os.profile (pnKey a) := by
  let p := buffers a
  have bound := bound_calls e d
  let m := Space.X86_64.registered (spaceOS os)
  let f := spaceLoad (d.load .space)
  have proof := space_equal os
  have abi := proof.callingConvention.2 f s es t run.1 run.2
  have mem := (proof.referenceOutput f s es t run.1 run.2).1
  have trace := proof.publicControlAndAddresses.1 f s es t run.1 run.2
  have footprint := proof.memoryBounds f s es t run.1 run.2
  have publicKey : m.publicKey f s = pnKey a := by
    have sp : s.regs.rsp = p.childSP os.profile := by rw [child_sp]; exact h.sp
    have ret : f.actualCall + 5 = linkPC p .space :=
      (space_link _).trans (continuation_eq bound .space)
    have dest : f.actualEntry = childEntry p .space :=
      (space_entry _).trans (destination bound .space)
    unfold pnKey
    change Space.Registered.Public.mk f.actualEntry s.regs.rdi s.regs.rsi s.regs.rsp
      (f.actualCall + 5) = _
    rw [dest,sp,ret,h.arg,h.out]
  have host : (spaceOS os).profile = os.profile := by cases os <;> rfl
  have success : t.regs.rax = 0 := Option.some.inj (proof.referenceStatus f s es t run.1 run.2)
  refine ⟨⟨success,abi.1.trans ((space_link _).trans (continuation_eq bound .space)),abi.2.1,
    abi.2.2.1,abi.2.2.2.1,abi.2.2.2.2,?_⟩,?_,?_,?_⟩
  · change t.mem = s.mem.writeSize .q s.regs.rsi (Space.Registered.result (Space.X86_64.input s)) at mem
    rw [h.out,h.index e,Quic.RecordGone.Registered.space_value] at mem
    exact mem
  · unfold pnTrace
    rw [← publicKey,← host]
    exact trace
  · rw [run.2.1];decide
  · rw [← publicKey,← host]
    exact footprint

end Quic.DiscardSpace.Machine.X86_64
