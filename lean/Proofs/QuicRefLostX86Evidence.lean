import Proofs.QuicRefLostX86Child
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {es : List RefStream.Registered.TraceEvent}

def answer (a : Invocation os) := RefAcked.lookup (arena a a.initial) (input a).toNat

def lookupKey (a : Invocation os) : RefStream.Registered.Public :=
  let p := buffers a
  ⟨childEntry p .find,p.state,p.request,p.arg os.profile,p.childSP os.profile,
    linkPC p .find,input a,a.input.key.slotOffset,a.input.key.path⟩

def lookupTrace (a : Invocation os) := RefStream.Registered.trace os.profile (lookupKey a)

structure FindEvidence (a : Invocation os) (s t : Cpu) : Prop where
  pc : t.rip = linkPC (buffers a) .find
  sp : t.regs.rsp = s.regs.rsp + 8
  live : t.ms = none
  keeps : RefStream.X86_64.nonvolatile t = RefStream.X86_64.nonvolatile s
  ambient : RefStream.X86_64.ambient t = RefStream.X86_64.ambient s
  mem : t.mem = s.mem.writeSize .q ((buffers a).arg os.profile) (answer a)

theorem FindRun.evidence (run : FindRun (d.load .find) s es t) (e : Loaded l a)
    (h : FindStart a s) :
    FindEvidence a s t ∧ es = lookupTrace a ∧ es.length ≤ 21 ∧
      RefStream.Registered.Footprint os.profile (lookupKey a) (buffers a).extent := by
  let p := buffers a
  have bound := bound_calls e d
  have key := h.matchesKey e
  let m := RefStream.X86_64.registered (findOS os)
  let f := findLoad (d.load .find)
  have proof := find_equal os
  have abi := proof.callingConvention.2 f s es t run.1 run.2
  have mem := (proof.referenceOutput f s es t run.1 run.2).1
  have trace := proof.publicControlAndAddresses.1 f s es t run.1 run.2
  have length := (proof.terminationAndBounds.2 f s es t run.1 run.2).1
  have footprint := proof.memoryBounds f s es t run.1 run.2
  have publicKey : m.publicKey f s = lookupKey a := by
    have sp : s.regs.rsp = p.childSP os.profile := by rw [child_sp]; exact h.sp
    have ret : f.actualCall + 5 = linkPC p .find :=
      (find_link _).trans (continuation_eq bound .find)
    have dest : f.actualEntry = childEntry p .find :=
      (find_entry _).trans (destination bound .find)
    unfold lookupKey
    change RefStream.Registered.Public.mk f.actualEntry s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp
      (f.actualCall + 5) (RefStream.X86_64.input s).refOffset (RefStream.X86_64.input s).slotOffset
      (RefStream.X86_64.input s).path = _
    rw [dest,sp,ret,key.offset,key.slot,key.path]
    rw [h.state,h.arg,h.out]
    rfl
  have host : (findOS os).profile = os.profile := by cases os <;> rfl
  refine ⟨⟨abi.1.trans ((find_link _).trans (continuation_eq bound .find)),abi.2.1,
    abi.2.2.1,abi.2.2.2.1,abi.2.2.2.2,?_⟩,?_,length,?_⟩
  · change t.mem = s.mem.writeSize .q s.regs.rdx (RefStream.X86_64.input s).word at mem
    rw [h.out,key.word] at mem
    exact mem
  · unfold lookupTrace
    rw [← publicKey,← host]
    exact trace
  · rw [← publicKey,← host,← h.size e]
    exact footprint

end Quic.RefLost.X86_64
