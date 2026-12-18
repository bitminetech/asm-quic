import Proofs.QuicFrameCloseX86Trace

namespace Quic.FrameClose.X86_64

open X86
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.PTOPeriodUncapped (extent apart connectionSize)
set_option linter.unusedSimpArgs false

theorem accepted (e : Loaded load a) (d : DrainLease a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 49)
    (ok : peerCode a.b.app (packetBytes a.b (original a)) =
      some (wordAt (bytes s.mem) (a.b.peer os.profile))) :
    ∃ es t, Route engine os.profile a.b (children a) (success a.b es) s t ∧
      Done (outcome a.b (original a)).1 a (after a.b (original a)) t ∧ Scheduled a es ∧ es.length ≤ 82 := by
  obtain ⟨u,setup,h,value⟩ := to_drain e c pc
  obtain ⟨es,v,drain,w,limit⟩ := runDrain e d h
  obtain ⟨held,dest,status⟩ := drainFrame e h ok value w
  obtain ⟨t,path,done,_⟩ := afterDrain e held dest status
  have first : Route engine os.profile a.b (children a) ((acceptLog a.b).map Observation.step) s u :=
    .block setup (acceptLogScope e)
  rw [succeeds ok]
  exact ⟨es,t,(first.append drain).append
    (.block path ((afterDrainLogScope e).append (exitLogScope e))),done,scheduled e h value w,limit⟩

theorem finish (e : Loaded load a) (d : DrainLease a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 27)
    (result : Decoded os.profile a.b (original a) (bytes s.mem) (some s.regs.rax)) :
    ∃ es t, Route engine os.profile a.b (children a) (suffix a.b (original a) es) s t ∧
      Done (outcome a.b (original a)).1 a (after a.b (original a)) t ∧ matchesPlan a es ∧ es.length ≤ 82 := by
  rcases decoderChoice (orig := original a) e.geometry e.input result with ⟨status,noFields,bad⟩|⟨next,n,status,bounds,le,pos,len,choice⟩
  · obtain ⟨u,run,held,_,dest,ret⟩ := checkStatus e c pc (val := 2) (Option.some.inj status)
    have start : Route engine os.profile a.b (children a) ((checkStatusLog a.b).map Observation.step) s u :=
      .block run (checkStatusLogScope e)
    obtain ⟨t,path,done,_⟩ := restore_exit e held dest ret
    have chk : checks a.b (original a) = none := by rw [checks,noFields];rfl
    simp only [suffix,chk,matchesPlan,reduceCtorEq,if_false,fails bad,afterRefused bad]
    exact ⟨[],t,start.append (.block path (exitLogScope e)),done,rfl,by decide⟩
  · obtain ⟨u,run,held,same,dest,_⟩ := checkStatus e c pc (val := 0) (Option.some.inj status)
    have start : Route engine os.profile a.b (children a) ((checkStatusLog a.b).map Observation.step) s u :=
      .block run (checkStatusLogScope e)
    rw [← same] at pos len
    obtain ⟨v,steps,control,eq,landing⟩ := checkLength e held dest pos len
    have middle : Route engine os.profile a.b (children a) ((checkLengthLog a.b).map Observation.step) u v :=
      .block steps (checkLengthLogScope e)
    rw [spaceLeft e.geometry le] at landing
    by_cases fit : n.toNat ≤ a.b.stop-next
    · rw [if_neg (Nat.not_lt.mpr fit)] at landing
      rw [if_pos fit,← same,← eq] at choice
      obtain ⟨es,t,good,done,schedule,limit⟩ := accepted e d control landing choice
      have chk : checks a.b (original a) = some true := by simp [checks,bounds,fit]
      simp only [suffix,chk,matchesPlan,if_true]
      exact ⟨es,t,start.append (middle.append good),done,schedule,limit⟩
    · rw [if_pos (Nat.lt_of_not_ge fit)] at landing
      rw [if_neg fit] at choice
      obtain ⟨t,path,done,_⟩ := tooLong e control landing
      have chk : checks a.b (original a) = some false := by simp [checks,bounds,fit]
      simp only [suffix,chk,matchesPlan,Option.some.injEq,Bool.false_eq_true,
        if_false,fails choice,afterRefused choice]
      exact ⟨[],t,start.append (middle.append
        (.block path ((tooLongLogScope e).append (exitLogScope e)))),done,rfl,by decide⟩

end Quic.FrameClose.X86_64
