import Proofs.QuicOnLossTimerARM64SpaceGrant
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : Lookup} {x : Address}


variable {es : List Space.Registered.TraceEvent}

def pnKey (p : Buffers) (k : Lookup) (pr : Profile) : Space.Registered.Public :=
  ⟨p.child .space,p.pnInput pr,p.pnOutput pr,
    p.fp pr,p.resume pr k.index⟩

def pnTrace (a : Invocation os) (k : Lookup) :=
  Space.Registered.trace os.profile (pnKey a.b k os.profile)

structure SpaceEvidence (a : Invocation os) (k : Lookup) (x : Address) (s t : State) : Prop where
  pc : t.pc = a.b.resume os.profile k.index
  sp : t.sp = s.sp
  live : t.status = .Running
  keeps : ∀ i : BitVec 5, i ≠ 0 → i ≠ 2 →
    t.regs.read i = s.regs.read i
  ambient : Space.ARM64.ambient t = Space.ARM64.ambient s
  mem : t.mem = s.mem.write64 (a.b.pnOutput os.profile) (Space.Registered.result x)

theorem SpaceRun.evidence (run : SpaceRun (a.calls k.index) s es t) (e : Loaded load a)
    (h : SpaceStart a k x s) :
    SpaceEvidence a k x s t ∧ es = pnTrace a k ∧ es.length ≤ 7 ∧
      Space.Registered.Footprint os.profile (pnKey a.b k os.profile) := by
  let p := buffers a
  have bound := e.bound
  let m := Space.ARM64.registered (spaceOS os)
  let f := spaceLoad (a.calls k.index)
  have proof := space_equal os
  have abi := proof.callingConvention.2 f s es t run.1 run.2
  have mem := (proof.referenceOutput f s es t run.1 run.2).1
  have trace := proof.publicControlAndAddresses.1 f s es t run.1 run.2
  have footprint := proof.memoryBounds f s es t run.1 run.2
  have publicKey : m.publicKey f s = pnKey a.b k os.profile := by
    have sp : s.sp = p.fp os.profile := h.sp
    have ret : f.actualCall + 4 = p.resume os.profile k.index :=
      (space_link _).trans (bound.returning k)
    have dest : f.actualEntry = p.child .space :=
      (space_entry _).trans (bound.lookup k)
    unfold pnKey
    change Space.Registered.Public.mk f.actualEntry (Space.ARM64.inputPtr s) (Space.ARM64.outputPtr s) s.sp
      (f.actualCall + 4) = _
    rw [dest,sp,ret,show Space.ARM64.inputPtr s = _ from h.arg,show Space.ARM64.outputPtr s = _ from h.out]
  have host : (spaceOS os).profile = os.profile := by cases os <;> rfl
  refine ⟨⟨abi.1.trans ((space_link _).trans (bound.returning k)),abi.2.1,
    abi.2.2.1,abi.2.2.2.1,abi.2.2.2.2,?_⟩,?_,?_,?_⟩
  · have out : Space.ARM64.outputPtr s = _ := h.out
    change t.mem = s.mem.write64 (Space.ARM64.outputPtr s) (Space.Registered.result (Space.ARM64.input s)) at mem
    rw [out,Space.ARM64.input,h.arg,h.index] at mem
    exact mem
  · unfold pnTrace
    rw [← publicKey,← host]
    exact trace
  · rw [run.2.1];decide
  · rw [← publicKey,← host]
    exact footprint


theorem SpaceStart.evidence (h : SpaceStart a k x s) (e : Loaded load a) (z : SpaceEnv a) :
    ∃ es t, SpaceRun (a.calls k.index) s es t ∧ SpaceEvidence a k x s t ∧
      es = pnTrace a k ∧ es.length ≤ 7 ∧ Space.Registered.Footprint os.profile (pnKey a.b k os.profile) := by
  obtain ⟨es,t,run⟩ := h.total e z
  exact ⟨es,t,run,run.evidence e h⟩

end Quic.OnLossTimer.ARM64
