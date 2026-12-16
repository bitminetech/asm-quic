import Proofs.RISCV64ResidentWord
import Proofs.QuicAssignIDsRISCV64Steps

noncomputable section
namespace Quic.AssignIDs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

private theorem storeWord (s t : RAMMachine) (imm : BitVec 12) (base src : regidx) (data : BitVec 64)
    (read : (rX_bits src).run s = .ok data s)
    (write : (vmem_write base (sign_extend imm) 8 data (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE imm src base 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = data := by
    change (data.extractLsb' 0 64).setWidth 64 = data
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    simp
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl

private theorem accessWord {s : RAMMachine} {pointer off physical : Baseline.Address}
    (base : regidx) (value : Baseline.Address) (rp : (rX_bits base).run s = .ok pointer s)
    (ram : OrdinaryWordWrite s (pointer + off) physical)
    (aligned : (pointer + off).toNat % 8 = 0) :
    (vmem_write base off 8 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical value) := by
  have unm := ram.unmasked
  have writes := virtualWordWrite ram aligned value
  simp only [EStateM.run] at rp unm writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, rp, unm, writes,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]


theorem regsPatch (m : RAMMachine) (p v : Baseline.Address) :
    (patchWord m p v).regs = m.regs := by
  unfold patchWord
  generalize List.range 8 = indices
  induction indices generalizing m with
  | nil => rfl
  | cons i is ih => exact (ih _).trans rfl

theorem patchFrame {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : ResidentFrame s.footprint s.machine m) (p v : Baseline.Address)
    (loc : p ∈ writeAddresses (key l s)) :
    ResidentFrame s.footprint s.machine (patchWord m (s.physicalAt p) v) :=
  resident_trans fr (resident_patchWord s.footprint m (s.physicalAt p) v
    (e.writableUnprotected p loc))

theorem connAligned {b : Layout} {input : Input} (wf : WellFormed b input) : b.conn.toNat % 8 = 0 := by
  apply data_mod8 _ _ wf.stateAligned
  unfold Layout.connOffset headerSize connectionSize
  omega

theorem slotAligned {b : Layout} {input : Input} (wf : WellFormed b input) (i : Nat) :
    (b.stream i).toNat % 8 = 0 := by
  apply data_mod8 _ _ wf.stateAligned
  unfold Layout.streamOffset headerSize connectionSize streamSize
  omega

theorem readAligned {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    (a : Baseline.Address) (which : a ∈ readAddresses (key l s)) : a.toNat % 8 = 0 := by
  unfold readAddresses at which
  rcases List.mem_append.mp which with fixed | row
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at fixed
    rcases fixed with rfl | rfl | rfl | rfl | rfl | rfl
    · exact e.wellFormed.offsetAligned
    · exact data_mod8 _ _ e.wellFormed.stateAligned (by decide)
    all_goals exact data_mod8 _ _ (connAligned e.wellFormed) (by decide)
  · obtain ⟨⟨slot, pending⟩, mem, addr⟩ := List.mem_flatMap.mp row
    simp only [List.mem_cons, List.not_mem_nil, or_false] at addr
    rcases addr with rfl | rfl <;>
      exact data_mod8 _ _ (slotAligned e.wellFormed slot) (by decide)

theorem writeInRead {k : Public} {a : Baseline.Address} (which : a ∈ writeAddresses k) :
    a ∈ readAddresses k := by
  obtain head | id := List.mem_cons.mp which
  · rw [head]
    exact List.mem_append_left _ (by simp)
  · obtain ⟨⟨slot, flag⟩, mem, eq⟩ := List.mem_filterMap.mp id
    cases flag
    · contradiction
    · have addr : k.layout.idWord slot = a := Option.some.inj eq
      rw [← addr]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(slot, true),mem,by simp⟩)

theorem loadStep {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : ResidentFrame s.footprint s.machine m) (i n : Nat) (site : i ∈ sites)
    (even : i % 2 = 0) (pc : m.regs.get? .PC = some (address l.actualEntry i))
    (src dst : regidx) (imm : BitVec 12) (reg : Register) (notNext : Register.nextPC ≠ reg)
    (loc pointer : Baseline.Address)
    (addrEq : pointer + sign_extend (m := 64) imm = loc)
    (which : loc ∈ readAddresses (key l s))
    (dec : decodedAt i = (n,.LOAD (imm,src,dst,false,8)))
    (ptr : (rX_bits src).run m = .ok pointer m)
    (stPtr : (rX_bits src).run (staged l.actualEntry m i n) =
      .ok pointer (staged l.actualEntry m i n))
    (val : RegisterType reg)
    (putVal : (wX_bits dst (mappedBytes (liveMapping s m) loc 8)).run (staged l.actualEntry m i n) =
      .ok () (put (staged l.actualEntry m i n) reg val)) :
    Executes [readAt l.actualEntry i n loc] m
      (retired (put (staged l.actualEntry m i n) reg val) (address l.actualEntry (i+n))) := by
  let q := staged l.actualEntry m i n
  have fq : ResidentFrame s.footprint s.machine q := afterStaging fr
  obtain ⟨status, mstatus, mprv⟩ := e.mstatus
  obtain ⟨mode, transMode⟩ := e.translationMode q fq.1
  have atStatus : q.regs.get? .mstatus = some status :=
    (fq.1 _ (by simp [ScratchRegister])).symm.trans mstatus
  have atUser : q.regs.get? .cur_privilege = some .User :=
    (fq.1 _ (by simp [ScratchRegister])).symm.trans e.mode
  have granted := e.dataRead q fq loc which
  have ram := granted.granted
  have unm := granted.unmasked
  have align := readAligned e loc which
  rw [← addrEq] at ram unm align
  have read := registerWordRead src stPtr unm status mode atStatus mprv atUser transMode ram align
  rw [addrEq] at read
  change _ = EStateM.Result.ok (Sail.Ok (mappedBytes (liveMapping s m) loc 8)) q at read
  have effect : (scalar (.LOAD (imm,src,dst,false,8))).run q =
      .ok (.Retire_Success ()) (put q reg val) := by
    have widthCheck : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run q = .ok () q := rfl
    change (execute_LOAD imm src dst false 8).run q = _
    simp only [execute_LOAD, run_bind, widthCheck]
    erw [read]
    change (wX_bits dst (extend_value false (mappedBytes (liveMapping s m) loc 8)) >>=
      fun _ => pure RETIRE_SUCCESS).run q = _
    rw [show ∀ x : Baseline.Address, extend_value false x = x from
      fun x => by simp [extend_value, sign_extend, Sail.BitVec.signExtend]]
    have written : (wX_bits dst (mappedBytes (liveMapping s m) loc 8)).run q =
        .ok () (put q reg val) := putVal
    simp only [run_bind, written, run_pure, RETIRE_SUCCESS]
  have obs : (observed (fetchWidth i n) (.LOAD (imm,src,dst,false,8))).run m =
      .ok (readAt l.actualEntry i n loc) m := by
    have readPC : (get_arch_pc ()).run m = .ok (address l.actualEntry i) m := run_read _ _ _ pc
    simp only [observed, run_bind, readPC, ptr, addrEq, run_pure]
    rfl
  exact step_one e fr i n site even pc _ dec _ _ rfl obs effect
    ((read_put_other _ _ _ _ notNext).trans (read_put _ _ _))

theorem storeStep {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    {m : RAMMachine} (fr : ResidentFrame s.footprint s.machine m) (i n : Nat) (site : i ∈ sites)
    (even : i % 2 = 0) (pc : m.regs.get? .PC = some (address l.actualEntry i))
    (src dest : regidx) (imm : BitVec 12) (loc pointer val : Baseline.Address)
    (addrEq : pointer + sign_extend (m := 64) imm = loc)
    (which : loc ∈ writeAddresses (key l s))
    (dec : decodedAt i = (n,.STORE (imm,src,dest,8)))
    (ptr : (rX_bits dest).run m = .ok pointer m)
    (stPtr : (rX_bits dest).run (staged l.actualEntry m i n) =
      .ok pointer (staged l.actualEntry m i n))
    (stValue : (rX_bits src).run (staged l.actualEntry m i n) =
      .ok val (staged l.actualEntry m i n)) :
    Executes [writeAt l.actualEntry i n loc] m
      (retired (patchWord (staged l.actualEntry m i n) (s.physicalAt loc) val)
        (address l.actualEntry (i+n))) := by
  let q := staged l.actualEntry m i n
  have fq : ResidentFrame s.footprint s.machine q := afterStaging fr
  have lease := e.dataWrite q fq loc which
  have align := readAligned e loc (writeInRead which)
  have leaseAt : OrdinaryWordWrite q (pointer + sign_extend (m := 64) imm) (s.physicalAt loc) := by
    rwa [addrEq]
  rw [← addrEq] at align
  have effect : (scalar (.STORE (imm,src,dest,8))).run q =
      .ok (.Retire_Success ()) (patchWord q (s.physicalAt loc) val) :=
    storeWord _ _ imm dest src val stValue (accessWord dest val stPtr leaseAt align)
  have obs : (observed (fetchWidth i n) (.STORE (imm,src,dest,8))).run m =
      .ok (writeAt l.actualEntry i n loc) m := by
    have readPC : (get_arch_pc ()).run m = .ok (address l.actualEntry i) m := run_read _ _ _ pc
    simp only [observed, run_bind, readPC, ptr, addrEq, run_pure]
    rfl
  exact step_one e fr i n site even pc _ dec _ _ rfl obs effect
    (by rw [regsPatch]; exact read_put _ _ _)

end Quic.AssignIDs.RISCV64
