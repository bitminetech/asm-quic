import Proofs.QuicOnLossTimerX86SpaceGrant
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : Lookup} {x : Address}


variable {es : List Space.Registered.TraceEvent}

def pnKey (p : Buffers) (k : Lookup) (pr : Profile) : Space.Registered.Public :=
  ⟨p.child .space,p.pnInput pr,p.pnOutput pr,
    p.childSP pr,p.resume pr k.index⟩

def pnTrace (a : Invocation os) (k : Lookup) :=
  Space.Registered.trace os.profile (pnKey a.b k os.profile)

structure SpaceEvidence (a : Invocation os) (k : Lookup) (x : Address) (s t : Cpu) : Prop where
  pc : t.rip = a.b.resume os.profile k.index
  sp : t.regs.rsp = s.regs.rsp + 8
  live : t.ms = none
  keeps : Space.X86_64.nonvolatile t = Space.X86_64.nonvolatile s
  ambient : Space.X86_64.ambient t = Space.X86_64.ambient s
  mem : t.mem = s.mem.writeSize .q (a.b.pnOutput os.profile) (Space.Registered.result x)

theorem SpaceRun.evidence (run : SpaceRun (a.calls k.index) s es t) (e : Loaded load a)
    (h : SpaceStart a k x s) :
    SpaceEvidence a k x s t ∧ es = pnTrace a k ∧ es.length ≤ 7 ∧
      Space.Registered.Footprint os.profile (pnKey a.b k os.profile) := by
  let p := buffers a
  have bound := e.bound
  let m := Space.X86_64.registered (spaceOS os)
  let f := spaceLoad (a.calls k.index)
  have proof := space_equal os
  have abi := proof.callingConvention.2 f s es t run.1 run.2
  have mem := (proof.referenceOutput f s es t run.1 run.2).1
  have trace := proof.publicControlAndAddresses.1 f s es t run.1 run.2
  have footprint := proof.memoryBounds f s es t run.1 run.2
  have publicKey : m.publicKey f s = pnKey a.b k os.profile := by
    have sp : s.regs.rsp = p.childSP os.profile := h.sp
    have ret : f.actualCall + 5 = p.resume os.profile k.index :=
      (space_link _).trans (bound.returning k)
    have dest : f.actualEntry = p.child .space :=
      (space_entry _).trans (bound.lookup k)
    unfold pnKey
    change Space.Registered.Public.mk f.actualEntry s.regs.rdi s.regs.rsi s.regs.rsp
      (f.actualCall + 5) = _
    rw [dest,sp,ret,h.arg,h.out]
  have host : (spaceOS os).profile = os.profile := by cases os <;> rfl
  refine ⟨⟨abi.1.trans ((space_link _).trans (bound.returning k)),abi.2.1,
    abi.2.2.1,abi.2.2.2.1,abi.2.2.2.2,?_⟩,?_,?_,?_⟩
  · change t.mem = s.mem.writeSize .q s.regs.rsi (Space.Registered.result (Space.X86_64.input s)) at mem
    rw [h.out,Space.X86_64.input,h.arg,h.index] at mem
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

end Quic.OnLossTimer.X86_64
