import Proofs.QuicRecvPNRISCV64Steps

noncomputable section

namespace Quic.RecvPN.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr retPC)

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

structure Decoded (l : Load .linuxRV) (s : RAMMachine) (pc : Address) (width : Nat)
    (i : instruction) : Prop where
  atPC : s.regs.get? .PC = some pc
  inside : pc ∈ sites l
  running : pc ≠ retPC l
  fetched : fetchDecode.run s = .ok (some (width,i)) s

private theorem observedPC {s : RAMMachine} {pc : Address} (atPC : s.regs.get? .PC = some pc) :
    (get_arch_pc ()).run s = .ok pc s := run_read s .PC pc atPC

theorem observeLoad {s : RAMMachine} {pc ptr : Address} {width : Nat} {base dst : regidx} {imm : BitVec 12}
    (atPC : s.regs.get? .PC = some pc) (pointer : (rX_bits base).run s = .ok ptr s) :
    (observed width (.LOAD (imm,base,dst,false,8))).run s =
      .ok (event pc width (some (ptr + sign_extend imm,8))) s := by
  simp only [observed, run_bind, observedPC atPC, pointer, run_pure, event]
  rfl

theorem observeStore {s : RAMMachine} {pc ptr : Address} {width : Nat} {base src : regidx} {imm : BitVec 12}
    (atPC : s.regs.get? .PC = some pc) (pointer : (rX_bits base).run s = .ok ptr s) :
    (observed width (.STORE (imm,src,base,8))).run s =
      .ok (event pc width none (some (ptr + sign_extend imm,8))) s := by
  simp only [observed, run_bind, observedPC atPC, pointer, run_pure, event]
  rfl

theorem observeScalar {s : RAMMachine} {pc : Address} {width : Nat} {i : instruction}
    (atPC : s.regs.get? .PC = some pc)
    (ordinary : match i with | .LOAD _ | .STORE _ => False | _ => True) :
    (observed width i).run s = .ok (event pc width) s := by
  cases i <;> first | contradiction | simp only [observed, run_bind, observedPC atPC, run_pure, event]

theorem loadEffect {l : Load .linuxRV} {g : Guest} {s t : RAMMachine} {pointer : Address} {base dst : regidx}
    (loaded : Loaded l g) (frame : CallFrame g s) (imm : BitVec 12)
    (source : (rX_bits base).run s = .ok pointer s)
    (grant : MayRead g (pointer+sign_extend imm))
    (destination : (wX_bits dst (liveWord g s (pointer+sign_extend imm))).run s = .ok () t) :
    (scalar (.LOAD (imm,base,dst,false,8))).run s = .ok (.Retire_Success ()) t := by
  obtain ⟨status, atStatus, mprv⟩ := loaded.mstatus
  rw [frame.1 .mstatus (by simp [Transient, ScratchRegister])] at atStatus
  have user := (frame.1 .cur_privilege (by simp [Transient, ScratchRegister])).symm.trans loaded.mode
  obtain ⟨mode, translated⟩ := loaded.translationMode s frame
  obtain ⟨unmasked, ram⟩ := loaded.dataRead s frame _ grant
  have word := registerWordRead base source unmasked status mode atStatus mprv user translated ram grant.1
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  change (execute_LOAD imm base dst false 8).run s = _
  unfold execute_LOAD
  simp only [run_bind]
  erw [width]
  dsimp only
  rw [word]
  change (wX_bits dst (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [show ∀ a : Address, extend_value false a = a from
    fun a => by simp [extend_value, sign_extend, Sail.BitVec.signExtend]]
  rw [run_bind]
  unfold liveWord at destination
  rw [destination]
  rfl

private theorem writeAt {s : RAMMachine} {pointer off physical : Address} {base : regidx}
    (data : Address) (read : (rX_bits base).run s = .ok pointer s)
    (ram : OrdinaryWordWrite s (pointer+off) physical)
    (aligned : (pointer+off).toNat % 8 = 0) :
    (vmem_write base off 8 data (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical data) := by
  have unmasked := ram.unmasked
  have writes := virtualWordWrite ram aligned data
  simp only [EStateM.run] at read unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, read, unmasked, writes,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

theorem storeEffect {l : Load .linuxRV} {g : Guest} {s : RAMMachine} {pointer data : Address} {base src : regidx}
    (loaded : Loaded l g) (frame : CallFrame g s) (imm : BitVec 12)
    (read : (rX_bits base).run s = .ok pointer s)
    (source : (rX_bits src).run s = .ok data s)
    (grant : MayWrite g (pointer+sign_extend imm)) :
    (scalar (.STORE (imm,src,base,8))).run s =
      .ok (.Retire_Success ()) (patchWord s (g.physicalAt (pointer+sign_extend imm)) data) := by
  have writes := writeAt data read (loaded.dataWrite s frame _ grant) grant.1
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = data := by
    change (data.extractLsb' 0 64).setWidth 64 = data
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    simp
  change (execute_STORE imm src base 8).run s = _
  simp only [execute_STORE, run_bind, run_pure, width, source]
  erw [low,writes]
  rfl

theorem addiEffect {s t : RAMMachine} {src dst : regidx} {data : Address} (imm : BitVec 12)
    (source : (rX_bits src).run s = .ok data s)
    (destination : (wX_bits dst (data+sign_extend imm)).run s = .ok () t) :
    (scalar (.ITYPE (imm,src,dst,.ADDI))).run s = .ok (.Retire_Success ()) t := by
  change (execute_ITYPE imm src dst .ADDI).run s = _
  simp only [execute_ITYPE, run_bind, source, run_pure]
  rw [destination]
  rfl

theorem addEffect {s t : RAMMachine} {lhs rhs dst : regidx} {left right : Address}
    (readLeft : (rX_bits lhs).run s = .ok left s)
    (readRight : (rX_bits rhs).run s = .ok right s)
    (destination : (wX_bits dst (left+right)).run s = .ok () t) :
    (scalar (.RTYPE (rhs,lhs,dst,.ADD))).run s = .ok (.Retire_Success ()) t := by
  change (execute_RTYPE rhs lhs dst .ADD).run s = _
  simp only [execute_RTYPE, run_bind, readLeft, readRight, run_pure]
  rw [destination]
  rfl

theorem shiftEffect {s t : RAMMachine} {src dst : regidx} {value : Address} (imm : BitVec 6)
    (source : (rX_bits src).run s = .ok value s)
    (destination : (wX_bits dst (Sail.shift_bits_left value
      (Sail.BitVec.extractLsb imm 5 0))).run s = .ok () t) :
    (scalar (.SHIFTIOP (imm,src,dst,.SLLI))).run s = .ok (.Retire_Success ()) t := by
  change (execute_SHIFTIOP imm src dst .SLLI).run s = _
  simp only [execute_SHIFTIOP, run_bind, source, run_pure]
  erw [destination]
  rfl

end Quic.RecvPN.RISCV64
