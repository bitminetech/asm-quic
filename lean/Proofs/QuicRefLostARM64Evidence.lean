import Proofs.QuicRefLostARM64Child
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}




variable {d : Children l} {es : List RefStream.Registered.TraceEvent}

def answer (a : Invocation os) := RefAcked.lookup (arena a a.initial) (input a).toNat

def lookupKey (a : Invocation os) : RefStream.Registered.Public :=
  let p := buffers a
  ⟨childEntry p .find,p.state,p.request,p.arg os.profile,p.childSP os.profile,
    linkPC p .find,input a,a.input.key.slotOffset,a.input.key.path⟩

def lookupTrace (a : Invocation os) := RefStream.Registered.trace os.profile (lookupKey a)

structure FindEvidence (a : Invocation os) (s t : State) : Prop where
  pc : t.pc = linkPC (buffers a) .find
  sp : t.sp = s.sp
  live : t.status = .Running
  keeps : ∀ i : BitVec 5, i ≠ 0 → i ≠ 1 → i ≠ 3 → i ≠ 4 → i ≠ 5 → i ≠ 6 → i ≠ 7 →
    t.regs.read i = s.regs.read i
  ambient : RefStream.ARM64.ambient t = RefStream.ARM64.ambient s
  mem : t.mem = s.mem.write64 ((buffers a).arg os.profile) (answer a)

theorem FindRun.evidence (run : FindRun (d.load .find) s es t) (e : Loaded l a)
    (h : FindStart a s) :
    FindEvidence a s t ∧ es = lookupTrace a ∧ es.length ≤ 21 ∧
      RefStream.Registered.Footprint os.profile (lookupKey a) (buffers a).extent := by
  let p := buffers a
  have bound := bound_calls e d
  have key := h.matchesKey e
  let m := RefStream.ARM64.registered (findOS os)
  let f := findLoad (d.load .find)
  have proof := find_equal os
  have abi := proof.callingConvention.2 f s es t run.1 run.2
  have mem := (proof.referenceOutput f s es t run.1 run.2).1
  have trace := proof.publicControlAndAddresses.1 f s es t run.1 run.2
  have length := (proof.terminationAndBounds.2 f s es t run.1 run.2).1
  have footprint := proof.memoryBounds f s es t run.1 run.2
  have publicKey : m.publicKey f s = lookupKey a := by
    have sp : s.sp = p.childSP os.profile := by rw [child_sp]; exact h.sp
    have ret : f.actualCall + 4 = linkPC p .find :=
      (find_link _).trans (continuation_eq bound .find)
    have dest : f.actualEntry = childEntry p .find :=
      (find_entry _).trans (destination bound .find)
    unfold lookupKey
    change RefStream.Registered.Public.mk f.actualEntry (RefStream.ARM64.state s) (RefStream.ARM64.refWord s) (RefStream.ARM64.output s) s.sp
      (f.actualCall + 4) (RefStream.ARM64.input s).refOffset (RefStream.ARM64.input s).slotOffset
      (RefStream.ARM64.input s).path = _
    rw [dest,sp,ret,key.offset,key.slot,key.path]
    have st : RefStream.ARM64.state s = p.state := h.state
    have arg : RefStream.ARM64.refWord s = p.request := h.arg
    have out : RefStream.ARM64.output s = p.arg os.profile := h.out
    rw [st,arg,out]
    rfl
  have host : (findOS os).profile = os.profile := by cases os <;> rfl
  refine ⟨⟨abi.1.trans ((find_link _).trans (continuation_eq bound .find)),abi.2.1,
    abi.2.2.1,abi.2.2.2.1,abi.2.2.2.2,?_⟩,?_,length,?_⟩
  · have out : RefStream.ARM64.output s = _ := h.out
    change t.mem = s.mem.write64 (RefStream.ARM64.output s) (RefStream.ARM64.input s).word at mem
    rw [out,key.word] at mem
    exact mem
  · unfold lookupTrace
    rw [← publicKey,← host]
    exact trace
  · rw [← publicKey,← host,← h.size e]
    exact footprint

end Quic.RefLost.ARM64
