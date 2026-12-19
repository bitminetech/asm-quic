import Expected.QuicOnLossTimerX86PeriodRaw
import Proofs.QuicOnLossTimerPeriodTrace
import Proofs.QuicOnLossTimerX86PeriodGrant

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

theorem periodResume (e : Loaded load a) :
    a.b.resume os.profile 5 = a.b.child .period + 5968 := by
  have dst := destination e.link e.located e.incoming.1 5
  have kind : (callSite os.profile 5).kind = .period := by cases os <;> rfl
  rw [kind] at dst
  have off : BitVec.ofNat 64 (callOffset os.profile 5 + os.profile.callLength) =
      (callSite os.profile 5).entry - (linkMap os.profile).entry + 5968 := by
    cases os <;> rfl
  rw [Buffers.resume,dst,off,BitVec.add_assoc]

theorem periodTraceBefore (base : Address) (s : Cpu) :
    BeforeReturn (base + 5968) (PTOPeriodUncapped.X86_64.fullTrace base s) := by
  simp only [PTOPeriodUncapped.X86_64.fullTrace,
    PTOPeriodUncapped.X86_64.invalidTrace,
    PTOPeriodUncapped.X86_64.varianceTrace,
    PTOPeriodUncapped.X86_64.frontTrace,
    PTOPeriodUncapped.X86_64.smoothTrace,
    PTOPeriodUncapped.X86_64.failureTail,
    PTOPeriodUncapped.X86_64.delayPrefix,
    PTOPeriodUncapped.X86_64.delayedRoute,
    PTOPeriodUncapped.X86_64.delayTrace,
    PTOPeriodUncapped.X86_64.countTrace,
    PTOPeriodUncapped.X86_64.backoffTrace,
    PTOPeriodUncapped.X86_64.successTail,
    PTOPeriodUncapped.X86_64.remainingTrace,
    PTOPeriodUncapped.X86_64.address,
    List.map_cons,List.map_nil,beforeMapIf,beforeAppend,beforeCons,beforeNil,beforeIf,
    beforeOffset,ite_self,and_true,true_and,ne_eq,reduceCtorEq,BitVec.ofNat_eq_ofNat,
    Nat.reduceMul,BitVec.reduceEq,not_false_eq_true]

theorem periodUnique {base ret : Address} {u : Cpu}
    {es fs : List PTOPeriodUncapped.Event}
    (left : PTOPeriodUncapped.X86_64.FetchedFull base s es t)
    (right : PTOPeriodUncapped.X86_64.FetchedFull base s fs u)
    (a : t.rip = ret) (b : u.rip = ret)
    (pre : BeforeReturn ret es) (pre' : BeforeReturn ret fs) : t = u ∧ es = fs := by
  induction left generalizing fs u with
  | done =>
    cases right with
    | done => exact ⟨rfl,rfl⟩
    | next obs _ _ =>
      exact False.elim ((beforeCons.mp pre').1 a)
  | next obs op _ ih =>
    cases right with
    | done =>
      exact False.elim ((beforeCons.mp pre).1 b)
    | next obs' other tail =>
      cases Option.some.inj (op.symm.trans other)
      obtain ⟨rfl,rfl⟩ := ih tail a b (beforeCons.mp pre).2 (beforeCons.mp pre').2
      exact ⟨rfl,rfl⟩

theorem periodRaw_unique {base ret : Address} {u : Cpu}
    (left : periodRaw base ret s t) (right : periodRaw base ret s u) : t = u := by
  obtain ⟨_,a,b,c⟩ := left
  obtain ⟨_,d,e,f⟩ := right
  exact (periodUnique a d b e c f).1

end Quic.OnLossTimer.X86_64
