import Proofs.QuicFrameCloseRISCV64Trace

noncomputable section
namespace Quic.FrameClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.PTOPeriodUncapped (extent apart connectionSize)
set_option linter.unusedSimpArgs false

theorem accepted (e : Loaded load a) (d : DrainLease a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 58))
    (ok : peerCode a.b.app (packetBytes a.b (original a)) =
      some (wordAt (bytes a s) (a.b.peer .linuxRV))) :
    ∃ es t, Route engine .linuxRV a.b (children a) (success a.b es) s t ∧
      Done (outcome a.b (original a)).1 a (after a.b (original a)) t ∧ Scheduled a es ∧ es.length ≤ 82 := by
  obtain ⟨u,setup,h,value⟩ := to_drain e c pc
  obtain ⟨es,v,drain,w,limit⟩ := runDrain e d h
  obtain ⟨held,dest,status⟩ := drainFrame e h ok value w
  obtain ⟨t,path,done,_⟩ := afterDrain e held dest status
  have first : Route engine .linuxRV a.b (children a) ((acceptLog a.b).map Observation.step) s u :=
    .block setup (acceptLogScope e)
  rw [succeeds ok]
  exact ⟨es,t,(first.append drain).append
    (.block path ((afterDrainLogScope e).append (exitLogScope e))),done,scheduled e h value w,limit⟩

theorem finish (e : Loaded load a) (d : DrainLease a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 40))
    (result : Decoded .linuxRV a.b (original a) (bytes a s) (s.regs.get? .x10)) :
    ∃ es t, Route engine .linuxRV a.b (children a) (suffix a.b (original a) es) s t ∧
      Done (outcome a.b (original a)).1 a (after a.b (original a)) t ∧ matchesPlan a es ∧ es.length ≤ 82 := by
  rcases decoderChoice (orig := original a) e.geometry e.input result with ⟨status,noFields,bad⟩|⟨next,n,status,bounds,le,pos,len,choice⟩
  · obtain ⟨u,run,held,_,dest,ret⟩ := checkStatus e c pc (val := 2) status
    have start : Route engine .linuxRV a.b (children a) ((checkStatusLog a.b).map Observation.step) s u :=
      .block run (checkStatusLogScope e)
    obtain ⟨t,path,done,_⟩ := restore_exit e held dest ret
    have chk : checks a.b (original a) = none := by rw [checks,noFields];rfl
    simp only [suffix,chk,matchesPlan,reduceCtorEq,if_false,fails bad,afterRefused bad]
    exact ⟨[],t,start.append (.block path (exitLogScope e)),done,rfl,by decide⟩
  · obtain ⟨u,run,held,same,dest,_⟩ := checkStatus e c pc (val := 0) status
    have start : Route engine .linuxRV a.b (children a) ((checkStatusLog a.b).map Observation.step) s u :=
      .block run (checkStatusLogScope e)
    rw [← same] at pos len
    obtain ⟨v,steps,control,eq,landing⟩ := checkLength e held dest pos len
    have middle : Route engine .linuxRV a.b (children a) ((checkLengthLog a.b).map Observation.step) u v :=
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

end Quic.FrameClose.RISCV64
