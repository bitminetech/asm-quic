import Expected.QuicTPIntRISCV64Call
import Proofs.QuicTPIntRISCV64Width
import Proofs.QuicTPIntRISCV64SaveChain
import Proofs.QuicTPIntRISCV64Stage
import Proofs.QuicTPIntRISCV64Finish
import Proofs.QuicTPIntReference

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000

private theorem stage_frame (s : RAMMachine) (base : Address) (p : CallPlan) (i : Fin 3)
    (bound : (p.stage i).data.value.toNat < 2^62)
    (entry : StageEntry s base i (p.stage i).data bound (p.stage i).material (p.stage i).leaf)
    (f : StageFrame p i) :
    StageExecution s base i (p.stage i) ∧
      (∀ a, ¬ onStack p a → (stageDone base i (p.stage i)).mem[a]? = s.mem[a]?) := by
  let k := p.stage i
  obtain ⟨t,trace,bridge,steps,jal,run,leafBase,leafLink,result,select,word,bytes,_,_,_,frame,_⟩ :=
    stage_equal s base i k.data bound k.material k.leaf entry
  have finished : writerReturn k.leaf = t := by unfold writerReturn; rw [run]
  have stageRun : StageExecution s base i k := by
    unfold StageExecution stageDone
    rw [finished]
    exact ⟨bridge,copy_path_of_steps executeWriterSetup
      (writerState (bridgeFinish s base i k.data) base i k.data) 7 steps,jal,⟨trace,run⟩,
      leafBase,leafLink,copy_path_of_steps executeWriterResult (writerResultState t base i
        (stageResultData k.data k.material)) 4 result,select,word,bytes⟩
  refine ⟨stageRun,?_⟩
  intro a outside
  have no (addr : Nat) (inside : onStack p addr) : a ≠ addr := fun eq => outside (eq ▸ inside)
  simpa only [stageDone,k,finished] using
    frame a (fun j hj => no _ (f.copy j hj)) (fun j hj => no _ (f.leaf j hj))
      (fun j hj => no _ (f.value j hj)) (fun j hj => no _ (f.capacity j hj))
      (fun j hj => no _ (f.cursor j hj))

theorem call_equal : CallExpected := by
  intro base s p e
  dsimp only
  let saved := callSaved s base p
  let u := p.input
  let w := p.width
  let f := p.finish
  let q := stageDone base 2 (p.stage 2)
  let t := finishDone q base f
  let wire := tpWire p e.validID e.validValue
  obtain ⟨prologue,_,_,prologueFrame⟩ := save_chain_equal s base p.originalSP p.savedPhysical p.saved e.prologue
  obtain ⟨m,img⟩ := e.widthFetch.fetch
  obtain ⟨wret,pcs,steps,jal,ran,_,wbase,wlink,_,_,_,_,_,_,_,_,widthMem⟩ :=
    width_equal saved base u m e.setup e.widthFetch.atSiteEven e.widthFetch.targetEven e.widthFetch.zca
      e.widthFetch.landing e.widthFetch.stagedZca img w e.widthPlace
  have widthState : widthReturn w = wret := by unfold widthReturn; rw [ran]
  have stageFacts (i : Fin 3) : StageExecution (stageStart base p i) base i (p.stage i) ∧
      (∀ a, ¬ onStack p a → (stageDone base i (p.stage i)).mem[a]? = (stageStart base p i).mem[a]?) := by
    obtain ⟨bound,ent⟩ := e.stages i
    exact stage_frame (stageStart base p i) base p i bound ent (e.stageFrame i)
  obtain ⟨finish,_,finalPC,finalSP,finalABI,output⟩ := finish_equal q base f e.finish
  have stableStage (a : Nat) (outside : ¬ onStack p a) : q.mem[a]? = s.mem[a]? := by
    have pre0 := (stageFacts 0).2 a outside
    have pre1 := (stageFacts 1).2 a outside
    have pre2 := (stageFacts 2).2 a outside
    have written : wret.mem[a]? = saved.mem[a]? := by
      rw [widthMem.2.2]
      apply patchWord_outside
      intro i hi eq
      exact outside (eq ▸ e.widthFrame i hi)
    have preserved : saved.mem[a]? = s.mem[a]? :=
      prologueFrame a (fun i hi j hj eq => outside (eq ▸ e.savedFrame i hi j hj))
    have w0 : (stageStart base p 0).mem[a]? = s.mem[a]? := by
      rw [show stageStart base p 0 = widthReturn w by rfl,widthState]
      exact written.trans preserved
    exact pre2.trans (pre1.trans (pre0.trans w0))
  have status : finishShort f ↔ p.input.capacity.toNat < wire.length := by
    unfold finishShort
    rw [show f.available = p.input.capacity from e.finishCapacityArg,
       show f.payload.wire = wire.map UInt8.toBitVec from e.wire,List.length_map]
  have result := (reference_equal (UInt64.ofBitVec p.input.id) (UInt64.ofBitVec p.input.value)
    (UInt64.ofBitVec p.input.capacity) e.validID e.validValue).2.2.2.2
  refine ⟨⟨prologue,copy_path_of_steps executeSetup (setupState saved base u) 6 steps,jal,wbase,wlink,
    ⟨pcs,?_⟩,fun i => (stageFacts i).1,finish⟩,?_,?_,?_,?_,result⟩
  · simpa only [w,widthState] using ran
  · exact finalPC.trans (congrArg some e.finishTarget)
  · have restored : f.sp+192 = p.originalSP := by
      rw [show f.sp = p.input.frame from e.finishSP,e.stackFrame]
      unfold frameStack
      bv_omega
    exact finalSP.trans (congrArg some restored)
  · intro i
    rw [show f.saved = p.saved from e.finishSaved] at finalABI
    exact (finalABI i).trans (e.calleeRegs i).symm
  · by_cases short : p.input.capacity.toNat < wire.length
    · rw [if_pos short]
      rw [if_pos (status.mpr short)] at output
      exact ⟨output.1,fun a outside =>
        (congrArg (fun m => m[a]?) output.2).trans (stableStage a outside)⟩
    · rw [if_neg short]
      rw [if_neg (fun h => short (status.mp h))] at output
      obtain ⟨ok,header,payload,frame⟩ := output
      have n : f.payload.wire.length = wire.length := by rw [show f.payload.wire = wire.map UInt8.toBitVec from e.wire,List.length_map]
      refine ⟨ok,?_,?_,?_⟩
      · intro i hi
        simpa only [finishSize,n] using header i hi
      · intro i hi
        have bound : i < f.payload.wire.length := by rwa [n]
        have result := payload i bound
        simpa only [show f.payload.wire = wire.map UInt8.toBitVec from e.wire,List.getElem_map] using result
      · intro a outside headerOut payloadOut
        have h := frame a headerOut (fun i hi => payloadOut i (by rwa [← n]))
        exact h.trans (stableStage a outside)

end Quic.TPInt.RISCV64
