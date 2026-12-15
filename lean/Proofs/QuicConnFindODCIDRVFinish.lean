import Proofs.QuicConnFindODCIDRVPrepare
import Proofs.QuicShellAddressRISCV64Effects

noncomputable section
namespace Quic.ConnFindODCID.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract Registered

set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

variable {l : Load .linuxRV} {x : Invocation} {e : Entry l x} {s t : RAMMachine} {off : Nat}
private theorem registerWordWrite {s : RAMMachine} {address base offset physical : Address}
    (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (baseReg : regidx) (pointer : (rX_bits baseReg).run s = .ok base s) (addressAt : base + offset = address) (word : Address) :
    (vmem_write baseReg offset 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical word) := by
  have unmasked := ram.unmasked
  have writes := virtualWordWrite ram aligned word
  simp only [EStateM.run] at pointer unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, pointer, unmasked, writes, addressAt,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

theorem run_store_word {s : RAMMachine} {address base physical word : Address} (reg : regidx)
    (imm : BitVec 12) (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (baseReg : regidx) (pointer : (rX_bits baseReg).run s = .ok base s) (addressAt : base + sign_extend (m := 64) imm = address)
    (source : (rX_bits reg).run s = .ok word s) :
    (execute_STORE imm reg baseReg 8).run s = .ok (.Retire_Success ()) (patchWord s physical word) := by
  have writes := registerWordWrite ram aligned baseReg pointer addressAt word
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, run_pure, width, source]
  erw [low, writes]
  rfl


theorem leave {status : Word} (h : Ready e off s) (bound : off < (image .linuxRV).length)
    (decode : fetchOpcode.run s = .ok (some (.JALR (0,r 1,r 0))) s)
    (result : s.regs.get? .x10 = some status) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(off,4)] []) t ∧
      t.regs.get? .PC = some (l.actualCall+4) ∧ t.regs.get? .x10 = some status ∧
      t.mem = s.mem ∧ ControlsAgree x.cpu t := by
  have f := stageFrame h
  have ex := Quic.ShellAddress.RISCV64.return_to_link (stage l s off)
    (l.actualCall+4) (site l (off+4))
    ((f.1 .x1 (by simp [ScratchRegister])).symm.trans e.link) (read_put _ _ _) e.targetAligned
    (zcaStage h) (landing_disabled_of_frame f e.misa e.supervisor e.machine e.privilege)
  refine ⟨_,one h bound decode rfl ex (read_put _ _ _),read_put _ _ _,?_,rfl,
    (frame_trans f (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister]))
      (frame_put _ _ _ _ (by simp [ScratchRegister])))).1⟩
  simp (config := {decide := true}) only [stage,read_put_other,result]

theorem Prefix.finish {target : Word} {tr : Trace} (pre : Prefix target s tr t)
    (pc : t.regs.get? .PC = some target) : Fetched target s tr t := by
  simpa only [join,List.append_nil] using pre (.done t pc)

theorem insufficient {tr : Trace} (e : Entry l x) (short : reader.capacity x.mapping x.buffers < 32)
    (h : Ready e 200 s) (f : Inputs x s) (pre : Prefix (l.actualCall+4) x.cpu tr s)
    (shape : tr = emit l.actualEntry [(0,4),(4,4),(8,4)] [⟨.read,x.buffers.capacity,8⟩]) :
    registered.Run l x := by
  subst tr
  obtain ⟨a,ha⟩ := step200 h
  obtain ⟨t,b,pc,status,mem,abi⟩ := leave ha (status := 1) (by decide) (ins204 ha)
    (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other])
  have path : Fetched (l.actualCall+4) x.cpu (trace .linuxRV (key l x)) t := by
    simp only [key,Read.path,if_pos short]
    exact Prefix.finish (pre.append (a.append b)) pc
  have unchanged : t.mem = x.cpu.mem := mem.trans f.mem
  refine ⟨{x with cpu := t},⟨rfl,path⟩,?_,?_,?_,pc,abi⟩
  · simp only [registered,key,Read.path,if_pos short]; exact status
  · have ans : registered.answer x = (1,none) := by
      simp only [registered,Read.answer,ConnFindODCID.result,if_pos short]
    unfold Machine.Output
    rw [ans]; exact unchanged
  · intro a _
    change t.mem[a]? = x.cpu.mem[a]?
    rw [unchanged]

theorem writeResult {v : Word} (pub : Publish e v s) :
    ∃ t, Prefix (l.actualCall+4) s (endTrace .linuxRV l.actualEntry x.buffers x.stack) t ∧
      t.regs.get? .PC = some (l.actualCall+4) ∧ t.regs.get? .x10 = some 0 ∧
      t.mem = (patchWord x.cpu x.outputPhysical v).mem ∧ ControlsAgree x.cpu t := by
  obtain ⟨h,f,val⟩ := pub
  let u := stage l s 212
  let a := patchWord u x.outputPhysical v
  let d := put a .PC (site l 216)
  have frame := stageFrame h
  have ram := e.wordPlatform.transport _ _ _ _ frame e.writable
  have eff : (execute_STORE 0 (r 17) (r 15) 8).run u = .ok (.Retire_Success ()) a := by
    refine run_store_word (r 17) 0 ram (e.layout.aligned x.buffers.outputRegion (by simp))
      (r 15) (base := x.buffers.output) (read15 ?_) (BitVec.add_zero _) (read17 ?_)
    · exact (read_put_other _ _ _ _ (by decide)).trans f.output
    · exact (read_put_other _ _ _ _ (by decide)).trans val
  have obs : observe s (.STORE (0,r 17,r 15,8)) = [⟨.write,x.buffers.output,8⟩] := by
    simp only [observe,read15 f.output]
    exact congrArg (fun z => [Event.mk .write z 8]) (BitVec.add_zero x.buffers.output)
  have pcs : a.regs.get? .nextPC = some (site l 216) := read_put s .nextPC _
  have st : Prefix (l.actualCall+4) s (emit l.actualEntry [(212,4)] [⟨.write,x.buffers.output,8⟩]) d := one h (by decide) (ins212 h) obs eff pcs
  have hd : Ready e 216 d := ⟨frame_trans frame (frame_trans
    (frame_patchWord _ _ _ _ e.separatesOutput)
    (frame_put _ _ _ _ (by simp [ScratchRegister]))),read_put _ _ _⟩
  obtain ⟨clear,hc⟩ := step216 hd
  obtain ⟨t,ret,pc,status,mem,abi⟩ := leave hc (status := 0) (by decide) (ins220 hc)
    (by simp (config := {decide := true}) only [advance,stage,read_put,read_put_other])
  refine ⟨t,st.append (clear.append ret),pc,status,mem.trans ?_,abi⟩
  change (patchWord s x.outputPhysical v).mem = _
  simp only [patchWord,List.range_succ,List.range_zero,List.foldl_append,List.foldl_cons,
    List.foldl_nil,patchRAM,f.mem]

theorem publishResult {v : Word} {tr : Trace} (e : Entry l x)
    (pre : Prefix (l.actualCall+4) x.cpu tr s) (pub : Publish e v s)
    (val : publicResult (key l x).path = (0,some v))
    (complete : trace .linuxRV (key l x) = join tr (endTrace .linuxRV l.actualEntry x.buffers x.stack)) :
    registered.Run l x := by
  obtain ⟨t,tail,pc,status,mem,abi⟩ := writeResult pub
  have path := Prefix.finish (pre.append tail) pc
  rw [← complete] at path
  have ans : registered.answer x = (0,some v) := by
    simp only [registered,key] at val ⊢
    rw [answer_path _ _ _ e.layout.table,val]
  refine ⟨{x with cpu := t},⟨rfl,path⟩,?_,?_,?_,pc,abi⟩
  · simp only [registered,val,status]
  · unfold Machine.Output
    rw [ans]
    refine ⟨mem,?_⟩
    intro i hi
    simp only [registered,mem]
    exact patchWord_byte _ _ _ i hi
  · intro a outside
    change t.mem[a]? = _
    rw [mem]
    exact patchWord_outside _ _ _ a outside

end Quic.ConnFindODCID.RISCV64
