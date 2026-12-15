import Proofs.QuicRangesAddRISCV64Decode
import Proofs.RISCV64WordRAM

noncomputable section

namespace Quic.RangesAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load Event)
open Quic.CrxTouches.Registered (Obs)

/-- In addition to protected registers and RAM, track presence of every
    register supplied by the caller. A scratch write can change its value. -/
def Tracked (c : Invocation) (s : RAMMachine) : Prop :=
  stable c s ∧ ∀ r, (c.state.regs.get? r).isSome → (s.regs.get? r).isSome

def TrackedABI (load : Load .linuxRV) (c : Invocation) (t : RAMMachine) : Prop :=
  registered.complete load c t ∧ Tracked c t

theorem retire_of_fetchDecode (m after : RAMMachine) (pc next : Address) (width : Nat)
    (instr : instruction) (atPC : m.regs.get? .PC = some pc)
    (decoded : fetchDecode.run m = .ok (some (width, instr)) m)
    (effect : (execute instr).run (put m .nextPC (pc + BitVec.ofNat 64 width)) =
      .ok (.Retire_Success ()) after)
    (atNext : after.regs.get? .nextPC = some next) :
    (retireFetched execute).run m = .ok true (put after .PC next) := by
  unfold fetchDecode at decoded
  unfold retireFetched
  rw [run_bind] at decoded ⊢
  cases hfetch : (fetch ()).run m with
  | error => simp [hfetch] at decoded
  | ok result mid =>
    cases result <;> simp only [hfetch, run_bind, run_pure] at decoded ⊢
    case F_Base word =>
      cases h : (encdec_backwards word).run mid <;> simp only [h] at decoded ⊢
      case error => contradiction
      case ok =>
        simp only [EStateM.Result.ok.injEq, Option.some.injEq, Prod.mk.injEq] at decoded
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := decoded
        exact retire_decoded execute _ _ _ _ atPC effect atNext
    case F_RVC word =>
      cases h : (encdec_compressed_backwards word).run mid <;> simp only [h] at decoded ⊢
      case error => contradiction
      case ok =>
        simp only [EStateM.Result.ok.injEq, Option.some.injEq, Prod.mk.injEq] at decoded
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := decoded
        exact retire_decoded execute _ _ _ _ atPC effect atNext
    all_goals
      have h := congrArg (fun x => match x with | .ok v _ => v.isSome | .error _ _ => false) decoded
      cases h

theorem fetched_step {load : Load .linuxRV} {s staged : RAMMachine} {off width : Nat}
    {ins : instruction} {next : Address} {data : List Event}
    (site : off ∈ offsets)
    (apart : atOffset load.actualEntry off ≠ continuation load)
    (pc : s.regs.get? .PC = some (atOffset load.actualEntry off))
    (decoded : fetchDecode.run s = .ok (some (width, ins)) s)
    (observed : (observe (atOffset load.actualEntry off) width ins).run s =
      .ok ⟨⟨.fetch, atOffset load.actualEntry off,
        if (atOffset load.actualEntry off).toNat % 4 = 0 then 4 else width⟩, data, []⟩ s)
    (effect : (execute ins).run (put s .nextPC (atOffset load.actualEntry off + BitVec.ofNat 64 width)) =
      .ok (.Retire_Success ()) staged)
    (nextPC : staged.regs.get? .nextPC = some next) :
    transition load s ⟨⟨.fetch, atOffset load.actualEntry off,
        if (atOffset load.actualEntry off).toNat % 4 = 0 then 4 else width⟩, data, []⟩
      (put staged .PC next) :=
  ⟨off, site, width, ins, apart, pc, decoded, observed,
    retire_of_fetchDecode s staged _ next width ins pc decoded effect nextPC⟩

theorem decoded_at (load : Load .linuxRV) (c : Invocation) (s : RAMMachine) (off : Nat)
    (admitted : Admitted load c) (live : Tracked c s) (site : off ∈ offsets)
    (pc : s.regs.get? .PC = some (atOffset load.actualEntry off)) :
    ∃ width ins, fetchDecode.run s = .ok (some (width, ins)) s ∧
      expandedAt off = some (width, expand ins) := by
  obtain ⟨compressed, landing, grant⟩ := admitted.fetchGrants s off live.1 site pc
  have even : offsets.all (fun off => off % 2 = 0) = true := by decide +kernel
  have offsetEven : off % 2 = 0 := of_decide_eq_true (List.all_eq_true.mp even off site)
  have baseEven : load.actualEntry.toNat % 2 = 0 := by have := admitted.alignedEntry; omega
  have aligned : Sail.BitVec.access (atOffset load.actualEntry off) 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    rw [atOffset, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64),
      Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), baseEven, offsetEven]
  obtain ⟨width, ins, known, instruction⟩ := decode_listing s off site compressed landing
  exact ⟨width, ins, (fetch_encoded _ _ pc aligned compressed grant).trans known, instruction⟩

theorem execute_load_word {c : Invocation} {s : RAMMachine} {pointer : Address}
    (imm : BitVec 12) (src dst : regidx)
    (source : (rX_bits src).run s = .ok pointer s)
    (ram : readGrant c s (pointer + imm.signExtend 64) 8) :
    (execute_LOAD imm src dst false 8).run s =
      (wX_bits dst (mappedBytes (c.mapping s) (pointer + imm.signExtend 64) 8) >>= fun _ =>
        pure RETIRE_SUCCESS : SailM ExecutionResult).run s := by
  obtain ⟨grant, address, align, status, mode, ms, mp, user, tm⟩ := ram
  have value := registerWordRead src source address status mode ms mp user tm grant align
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  unfold execute_LOAD
  simp only [run_bind]
  erw [width]
  dsimp only
  rw [show sign_extend imm = imm.signExtend 64 from rfl, value]
  change (wX_bits dst (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [show ∀ data : Address, extend_value false data = data from
    fun data => by simp [extend_value, sign_extend, Sail.BitVec.signExtend]]
  rw [run_bind]

theorem execute_load_byte {c : Invocation} {s : RAMMachine} {pointer : Address}
    (imm : BitVec 12) (src dst : regidx)
    (source : (rX_bits src).run s = .ok pointer s)
    (ram : readGrant c s (pointer + imm.signExtend 64) 1) :
    (execute_LOAD imm src dst true 1).run s =
      (wX_bits dst ((mappedBytes (c.mapping s) (pointer + imm.signExtend 64) 1).zeroExtend 64) >>= fun _ =>
        pure RETIRE_SUCCESS : SailM ExecutionResult).run s := by
  obtain ⟨grant, address, align, status, mode, ms, mp, user, tm⟩ := ram
  have value := registerWidth1Read src source address status mode ms mp user tm grant align
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  unfold execute_LOAD
  simp only [run_bind]
  erw [width]
  dsimp only
  rw [show sign_extend imm = imm.signExtend 64 from rfl, value]
  change (wX_bits dst (extend_value true _) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [show ∀ data : BitVec 8, extend_value true data = data.zeroExtend 64 from
    fun data => by simp [extend_value, zero_extend, Sail.BitVec.zeroExtend]]
  rw [run_bind]

theorem execute_store_word (s t : RAMMachine) (imm : BitVec 12) (base src : regidx) (data : BitVec 64)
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

theorem register_word_write {s : RAMMachine} {pointer off physical : Address}
    (base : regidx) (value : Address) (rp : (rX_bits base).run s = .ok pointer s)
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

theorem execute_store_byte (s t : RAMMachine) (imm : BitVec 12) (base src : regidx) (data : BitVec 64)
    (read : (rX_bits src).run s = .ok data s)
    (write : (vmem_write base (sign_extend imm) 1 (data.setWidth 8) (.Store .Data)
      false false false).run s = .ok (.Ok true) t) :
    (execute_STORE imm src base 1).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data 7 0).setWidth (1 * 8) = data.setWidth 8 := by
    change (data.extractLsb' 0 8).setWidth 8 = data.setWidth 8
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl

end Quic.RangesAdd.RISCV64
