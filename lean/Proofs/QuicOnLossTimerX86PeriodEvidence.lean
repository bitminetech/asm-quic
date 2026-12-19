import Proofs.QuicOnLossTimerX86PeriodExecute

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

variable {x : Address}

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.PTOPeriodUncapped (smoothOffset varianceOffset countOffset delayOffset)

def periodResult (a : Invocation os) (x : Address) :=
  PTOPeriodUncapped.result (periodWords a.b (original a) x)

structure PeriodEvidence (a : Invocation os) (x : Address) (s t : Cpu) : Prop where
  status : t.regs.rax = (periodResult a x).1
  pc : t.rip = a.b.resume os.profile 5
  sp : t.regs.rsp = s.regs.rsp + 8
  live : t.ms = none

  keeps : PTOPeriodUncapped.X86_64.nonvolatile t = PTOPeriodUncapped.X86_64.nonvolatile s
  ambient : PTOPeriodUncapped.X86_64.ambient t = PTOPeriodUncapped.X86_64.ambient s
  mem : t.mem = match (periodResult a x).2 with
    | some w => s.mem.writeSize .q (a.b.work os.profile + 8) w
    | none => s.mem

def PeriodLog (a : Invocation os) (x : Address) (s : Cpu)
    (es : List PTOPeriodUncapped.Event) (t : Cpu) : Prop :=
  PeriodReport (PTOPeriodUncapped.X86_64.model (periodOS os))
    (periodKey os.profile a.b (periodWords a.b (original a) x)) s es t

theorem PeriodStart.evidence (h : PeriodStart a x s) (e : Loaded load a)
    (z : PeriodEnv a) (c : Anchored a s) :
    ∃ es t, PeriodLog a x s es t ∧
      periodRaw (a.b.child .period) (a.b.resume os.profile 5) s t ∧
      PeriodEvidence a x s t := by
  obtain ⟨es,t,r,run⟩ := h.execute e z c
  refine ⟨es,t,r,run,?_⟩
  have ret : PTOPeriodUncapped.X86_64.NormalReturn s t := r.returned
  obtain ⟨status,sp,go,live,keep,env⟩ := ret
  have arg := h.inputs e c
  rw [arg] at status
  have mem : t.mem = PTOPeriodUncapped.X86_64.referenceMemory s := r.mem
  unfold PTOPeriodUncapped.X86_64.referenceMemory at mem
  rw [arg,h.out] at mem
  exact ⟨status,go.trans h.link,sp,live,keep,env,mem⟩

theorem PeriodLog.same {s' t' : Cpu} {es fs}
    (r : PeriodLog a x s es t) (r' : PeriodLog a x s' fs t') : es = fs := by
  exact report_same (period_equal os) r r'

theorem PeriodLog.size {es} (r : PeriodLog a x s es t) : es.length ≤ 30 := by
  cases os <;> exact PeriodReport.size r

end Quic.OnLossTimer.X86_64
