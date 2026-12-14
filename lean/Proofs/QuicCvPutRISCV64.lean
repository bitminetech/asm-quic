import Proofs.QuicCvPutRISCV64Finish
import Proofs.QuicCvPutRISCV64Emit
import Proofs.QuicCvPutCopy

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.CvPut.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)


def startSites (k : Public) := gate ++ common ++ (if k.server then serverPart else clientPart) ++ rest

theorem beginCopy {l s} (e : Loaded l s) (ok : requiredSize ≤ (key l s).capacity) :
    ∃ t, Executes (events (key l s) (startSites (key l s))) s.machine t ∧ Copying l s t 0 := by
  let k := key l s
  let b := l.actualEntry
  obtain ⟨t,pre,fr,pc,_,y,z,_,w⟩ := emitText e ok
  let u := advance t .x12 (atOffset k.output 122) (address b 284)
  let v := advance u .x6 (atOffset k.hash 32) (address b 288)
  have setOut : Executes [event b 280] t u :=
    stepAdd e .payload rfl fr.1 pc k.output (runX12 z _)
  have fu : MachineFrame s u := fr.advance _ _ _ (by simp [ScratchRegister])
  have yu : u.regs.get? .x11 = some k.hash := by simp [u,advance,read_put_other,y,k]
  have limit : Executes [event b 284] u v :=
    stepAdd e .limit rfl fu.1 (atAdvance _ _ _ _) k.hash (runX11 yu _)
  have fv : MachineFrame s v := fu.advance _ _ _ (by simp [ScratchRegister])
  refine ⟨v,?_,atAdvance _ _ _ _,?_,?_,?_,fv,?_⟩
  · have sites : startSites k = lead k ++ [⟨280,4,.pure⟩,⟨284,4,.pure⟩] := by
      unfold startSites lead
      rw [List.append_assoc _ (rest.take 22)]
      rfl
    rw [sites,events,List.map_append]
    exact pre.append (setOut.append limit)
  · simp [v,advance,read_put_other,yu,k,address,atOffset]
  · simp [v,u,advance,read_put_other,read_put,k,address]
  · simp [v,advance,read_put_other,read_put,k,address]
  · rw [part,show snapshot (liveByte s s.machine) (key l s).hash 0 = [] by rfl,List.append_nil]
    exact w

theorem runComplete {l s} (e : Loaded l s) :
    let k := key l s
    ∃ t, Executes (plan k) s.machine t ∧ MachineFrame s t ∧ t.regs.get? .PC = some (continuation l) ∧
      Answer k (reg t .x10) (liveByte s s.machine) (liveByte s t) := by
  let k := key l s
  by_cases ok : requiredSize ≤ k.capacity
  · obtain ⟨u,pre,first⟩ := beginCopy e ok
    obtain ⟨v,copy,last⟩ := copyRun e ok 0 32 rfl first
    obtain ⟨t,ret,fr,pc,mem,status⟩ := exitRun e last.fr true last.pc
    refine ⟨t,?_,fr,pc,?_⟩
    · change Executes (plan k) _ _
      unfold plan path
      rw [if_pos (decide_eq_true ok)]
      have all := (pre.append copy).append ret
      simp only [startSites,if_true,events,List.map_append,List.append_assoc] at all ⊢
      exact all
    · change Answer k _ _ _
      rw [Answer,if_neg (Nat.not_lt.mpr ok),mem]
      exact ⟨status,last.data⟩
  · have start := entryGate e
    dsimp only at start
    rw [if_pos (show (key l s).capacity < 154 from Nat.lt_of_not_le ok)] at start
    obtain ⟨u,pre,f,site,_,_,_,_,w⟩ := start
    obtain ⟨t,ret,fr,pc,mem,status⟩ := exitRun e f false site
    refine ⟨t,?_,fr,pc,?_⟩
    · change Executes (plan k) _ _
      simp only [plan,path,decide_eq_true_eq,ok,if_false,events,List.map_append]
      exact pre.append ret
    · change Answer k _ _ _
      rw [Answer,if_pos (Nat.lt_of_not_le ok),mem]
      exact ⟨status,funext (fun q => w.2 q (by simp))⟩

theorem linux_equal : LinuxExpected := by
  apply completed machine plan
  · intro l s e
    change Guest at s
    change Loaded l s at e
    let k := key l s
    obtain ⟨t,exec,fr,pc,out⟩ := runComplete e
    have bounds := planBounds (decide (requiredSize ≤ k.capacity)) k.server
    have safe : ∀ event ∈ plan k, Safe .linuxRV 324 k event := eventsSafe e.geometry bounds.1
    have no (event : Access) (mem : event ∈ plan k) : event.pc ≠ continuation l := by
      obtain ⟨pos,inside,_⟩ := safe event mem
      intro eq
      apply e.geometry.resume
      change (codeRegion 324 k).Contains (continuation l)
      rw [← eq]
      unfold Within at inside
      exact ⟨inside.1,by omega⟩
    have ret := firstReturn exec pc no
    have frameOk : frame s {s with machine := t} := ⟨fr.1,fr.2,rfl⟩
    refine ⟨{s with machine := t},⟨ret,rfl⟩,e.geometry,rfl,out,frameOk,⟨pc,frameOk⟩,
      e.borrowed,safe,?_,?_⟩
    · change (plan k).length ≤ workBound .linuxRV
      rw [plan,events,List.length_map]
      exact bounds.2.1
    · intro event mem
      change event ∈ plan k at mem
      obtain ⟨row,h,rfl⟩ := List.mem_map.mp mem
      have good := List.all_eq_true.mp bounds.2.2 row h
      simp only [allowed,decide_eq_true_eq] at good
      refine ⟨Eq.trans (show (row.atKey k).width = row.width by
        cases row with | mk pc w op => cases op <;> rfl) good.1,row.pc,good.2,?_⟩
      cases row with | mk pc w op => cases op <;> rfl
  · intro l s es es' t t' a b
    change Guest at s t t'
    obtain ⟨aa,ea⟩ := a
    obtain ⟨bb,eb⟩ := b
    obtain ⟨eq,m⟩ := unique aa bb
    refine ⟨eq,?_⟩
    have same := congrArg (fun x : Guest => {x with machine := t.machine}) (ea.trans eb.symm)
    have ht : {t' with machine := t.machine} = t' := by rw [m]
    exact same.trans ht

end Quic.CvPut.RISCV64
