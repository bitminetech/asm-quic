import Expected.QuicOnLossTimerARM64PeriodRaw
import Proofs.QuicOnLossTimerPeriodTrace
import Proofs.QuicOnLossTimerARM64PeriodGrant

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

theorem periodResume (e : Loaded load a) :
    a.b.resume os.profile 5 = a.b.child .period + 5980 := by
  have dst := destination e.link e.located e.incoming.1 5
  have kind : (callSite os.profile 5).kind = .period := by cases os <;> rfl
  rw [kind] at dst
  have off : BitVec.ofNat 64 (callOffset os.profile 5 + os.profile.callLength) =
      (callSite os.profile 5).entry - (linkMap os.profile).entry + 5980 := by
    cases os <;> rfl
  rw [Buffers.resume,dst,off,BitVec.add_assoc]

theorem periodTraceBefore (base : Address) (s : State) :
    BeforeReturn (base + 5980) (PTOPeriodUncapped.ARM64.fullTrace base s) := by
  simp only [PTOPeriodUncapped.ARM64.fullTrace,
    PTOPeriodUncapped.ARM64.invalidTrace,
    PTOPeriodUncapped.ARM64.overflowTrace,
    PTOPeriodUncapped.ARM64.successTrace,
    PTOPeriodUncapped.ARM64.routeTrace,
    PTOPeriodUncapped.ARM64.eventAt,
    PTOPeriodUncapped.ARM64.addr,
    List.map_cons,List.map_nil,beforeMapIf,beforeAppend,beforeCons,beforeNil,beforeIf,
    beforeOffset,ite_self,and_true,true_and,ne_eq,reduceCtorEq,BitVec.ofNat_eq_ofNat,
    Nat.reduceMul,BitVec.reduceEq,not_false_eq_true]

theorem periodUnique {base ret : Address} {u : State}
    {es fs : List PTOPeriodUncapped.Event}
    (left : PTOPeriodUncapped.ARM64.Fetched (PTOPeriodUncapped.ARM64.program base) s es t)
    (right : PTOPeriodUncapped.ARM64.Fetched (PTOPeriodUncapped.ARM64.program base) s fs u)
    (a : t.pc = ret) (b : u.pc = ret)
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

theorem periodRaw_unique {base ret : Address} {u : State}
    (left : periodRaw base ret s t) (right : periodRaw base ret s u) : t = u := by
  obtain ⟨_,a,b,c⟩ := left
  obtain ⟨_,d,e,f⟩ := right
  exact (periodUnique a d b e c f).1

end Quic.OnLossTimer.ARM64
