import Proofs.QuicOnLossTimerARM64PeriodExecute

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

variable {x : Address}

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.PTOPeriodUncapped (smoothOffset varianceOffset countOffset delayOffset)

def periodResult (a : Invocation os) (x : Address) :=
  PTOPeriodUncapped.result (periodWords a.b (original a) x)

structure PeriodEvidence (a : Invocation os) (x : Address) (s t : State) : Prop where
  status : reg t 0 = (periodResult a x).1
  pc : t.pc = a.b.resume os.profile 5
  sp : t.sp = s.sp
  live : t.status = .Running

  keeps : ∀ r : BitVec 5, 7 ≤ r.toNat → reg t r = reg s r
  ambient : PTOPeriodUncapped.ARM64.ambient t = PTOPeriodUncapped.ARM64.ambient s
  mem : t.mem = match (periodResult a x).2 with
    | some w => s.mem.write64 (a.b.work os.profile + 8) w
    | none => s.mem

def PeriodLog (a : Invocation os) (x : Address) (s : State)
    (es : List PTOPeriodUncapped.Event) (t : State) : Prop :=
  PeriodReport (PTOPeriodUncapped.ARM64.model (periodOS os))
    (periodKey os.profile a.b (periodWords a.b (original a) x)) s es t

theorem PeriodStart.evidence (h : PeriodStart a x s) (e : Loaded load a)
    (z : PeriodEnv a) (c : Anchored a s) :
    ∃ es t, PeriodLog a x s es t ∧
      periodRaw (a.b.child .period) (a.b.resume os.profile 5) s t ∧
      PeriodEvidence a x s t := by
  obtain ⟨es,t,r,run⟩ := h.execute e z c
  refine ⟨es,t,r,run,?_⟩
  have ret : PTOPeriodUncapped.ARM64.NormalReturn s t := r.returned
  obtain ⟨go,sp,live,status,keep,env⟩ := ret
  have arg := h.inputs e c
  rw [arg] at status
  have mem : t.mem = PTOPeriodUncapped.ARM64.referenceMemory s := r.mem
  unfold PTOPeriodUncapped.ARM64.referenceMemory at mem
  rw [arg,h.out] at mem
  exact ⟨status,go.trans h.link,sp,live,keep,env,mem⟩

theorem PeriodLog.same {s' t' : State} {es fs}
    (r : PeriodLog a x s es t) (r' : PeriodLog a x s' fs t') : es = fs := by
  exact report_same (period_equal os) r r'

theorem PeriodLog.size {es} (r : PeriodLog a x s es t) : es.length ≤ 29 := by
  cases os <;> exact PeriodReport.size r

end Quic.OnLossTimer.ARM64
