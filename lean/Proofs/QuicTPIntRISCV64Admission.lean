import Expected.QuicTPIntRISCV64Admission
import Proofs.QuicTPIntRISCV64Grants
import Proofs.QuicTPIntRISCV64Call

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxHeartbeats 4600000
set_option maxRecDepth 25000

theorem admitStage {s base k v bound mat c} (g : StageGrant s base k v bound mat c) :
    StageEntry s base k v bound mat c := by
  let b := bridgeFinish s base k v
  obtain ⟨_,_,pc,sp,val,dst,_⟩ := writer_bridge_equal s base k v g.bridge
  have setup : WriterSetupEntry b base k v :=
    ⟨pc,sp,val,dst,g.setup.alignment,g.setup.valWrite,g.setup.capWrite,g.setup.dstWrite,g.setup.fetch⟩
  have placed := admitWriter b base k v c g.leaf setup bound
  refine ⟨g.bridge,setup,g.fetch,placed,g.dst,g.src,g.bytes,g.repr,g.injective,?_,?_⟩
  all_goals
    intro t trace ran
    obtain ⟨m,img⟩ := g.fetch.fetch
    obtain ⟨u,es,_,_,leaf,_,_,_,_,_,_,_,status,header,payload,frame,preserve⟩ :=
      writer_call_equal b base k v m setup g.fetch.atSiteEven g.fetch.targetEven g.fetch.zca
        g.fetch.landing g.fetch.stagedZca img c placed
    rw [ran] at leaf
    cases leaf
  case refine_2 =>
    apply g.copy t trace ran
    rw [g.bytes,stageWire]
    intro j hj
    rw [List.getElem_map]
    exact payload j (by simpa only [List.length_map] using hj)
  have ram := g.returned t trace ran
  have stack := preserve .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨status,stack.trans sp,ram.targetEven,ram.branchZca,ram.fetch,?_,?_⟩
  · apply ram.readCursor
    intro i hi
    let a := (v.cursorPhysical+BitVec.ofNat 64 i).toNat
    have small : (Quic.Vput.encode (UInt64.ofBitVec v.value) bound).length ≤ 8 := by
      rw [Quic.Vput.encode_loopBytes, Quic.Vput.loopBytes_length]
      unfold Quic.Vput.widthClass
      repeat first | split | decide
    have stable := frame a (fun j hj => g.disjoint i hi j (by omega))
    obtain ⟨_,_,_,_,_,_,_,mem⟩ := writer_setup_equal b base k v setup
    change t.mem[a]? = some ((v.cursor >>> (8 * i)).setWidth 8)
    have init : c.initial.mem = (writerState b base k v 7).mem := by rw [placed.state];rfl
    rw [stable,init,mem]
    exact patchWord_byte _ _ _ i hi
  · apply ram.readSize
    intro i hi
    change t.mem[(c.physical+BitVec.ofNat 64 i).toNat]? =
      some ((BitVec.ofNat 64 mat.wire.length >>> (8 * i)).setWidth 8)
    rw [g.bytes,stageWire,List.length_map]
    exact header i hi

theorem CallGrant.wire {s base p} (g : CallGrant s base p) :
    p.finish.payload.wire = (tpWire p g.validID g.validValue).map UInt8.toBitVec := by
  have part (i : Fin 3) {v : Address} (h : (p.stage i).data.value = v) (lt : v.toNat < 2^62) :
      (p.stage i).material.wire = stageWire v lt := by
    obtain ⟨_,e⟩ := g.stages i
    subst v
    exact e.bytes
  rw [g.composition,part 0 g.idStage g.validID,
    part 1 g.widthStage (widthWord_valid (UInt64.ofBitVec p.input.value) g.validValue),
    part 2 g.valueStage g.validValue]
  simp only [stageWire,tpWire,List.map_append,List.append_assoc]

private theorem extendScratch {s base p} (g : CallGrant s base p) (i : Fin 3)
    (prior : List (BitVec 8)) (n : stageOffset p i = prior.length)
    (h : BlockAt p (stageStart base p i) 0 prior) :
    BlockAt p (stageDone base i (p.stage i)) 0 (prior ++ (p.stage i).material.wire) := by
  obtain ⟨bound,grant⟩ := g.stages i
  have e := admitStage grant
  obtain ⟨t,tr,_,_,_,ran,_,_,_,_,_,_,_,_,payload,frame,_⟩ :=
    stage_equal _ _ _ _ _ _ _ e
  have done : writerReturn (p.stage i).leaf = t := by unfold writerReturn; rw [ran]
  intro j hj
  unfold stageDone
  rw [done]
  by_cases lt : j < prior.length
  · rw [List.getElem_append_left lt]
    obtain ⟨hc,hl,hv,ha,hd⟩ := (g.scratch i).prior (0+j) (by omega)
    exact (frame _ hc hl hv ha hd).trans (h j lt)
  · rw [List.getElem_append_right (by omega : prior.length ≤ j)]
    rw [List.length_append] at hj
    have k : j-prior.length < (p.stage i).material.wire.length := by omega
    have pos := (g.scratch i).dest _ k
    rw [show stageOffset p i + (j-prior.length) = 0+j by omega] at pos
    rw [← pos]
    exact payload _ k

theorem CallGrant.staged {s base p} (g : CallGrant s base p) :
    BlockAt p (stageDone base 2 (p.stage 2)) 0 p.finish.payload.wire := by
  have first := extendScratch g 0 [] rfl (by intro j hj; cases hj)
  rw [List.nil_append] at first
  have second := extendScratch g 1 _ rfl first
  rw [g.composition]
  exact extendScratch g 2 _ (by rw [List.length_append]; rfl) second

theorem CallGrant.finish {s base p} (g : CallGrant s base p) :
    FinishEntry (stageDone base 2 (p.stage 2)) base p.finish := g.finishRAM g.staged

theorem admitCall {s base p} (g : CallGrant s base p) : CallEntry s base p := by
  have width := admitWidth _ _ _ _ g.widthPlace g.setup g.validValue
  have stages (i : Fin 3) : ∃ h, StageEntry (stageStart base p i) base i (p.stage i).data h
      (p.stage i).material (p.stage i).leaf := by
    obtain ⟨bound,grant⟩ := g.stages i
    exact ⟨bound,admitStage grant⟩
  exact ⟨g.validID,g.validValue,g.regID,g.regValue,g.regCapacity,g.regResult,
    g.idAligned,g.valueAligned,g.capAligned,g.outAligned,g.stackAligned,g.calleeRegs,
    g.prologue,g.savedFrame,g.setup,g.widthFetch,width,g.widthFrame,
    stages,g.stageFrame,g.idStage,g.widthStage,g.valueStage,g.firstCursor,
    g.nextCursor,g.thirdCursor,g.stackFrame,g.finishSP,g.finishCapacityArg,g.finishOutput,
    g.finishTarget,g.finishLink,g.finishSaved,g.wire,g.finish⟩

end Quic.TPInt.RISCV64
