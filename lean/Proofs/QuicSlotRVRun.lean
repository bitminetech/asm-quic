import Expected.QuicSlotRVAudit
import Proofs.QuicSlotRVFetch
import Proofs.RISCV64WordRAM
import Proofs.RISCV64StableRAM

noncomputable section
namespace Quic.Slot.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract

set_option maxRecDepth 8192
set_option maxHeartbeats 30000000
set_option linter.unusedSimpArgs false

private theorem readWord {m : LinuxMapping} {s t : RAMMachine} {scope footprint}
    (platform : StableOrdinaryRAM s m footprint scope) (lease : OrdinaryWordWrite s output physical)
    (frame : ProtectedFrame footprint s t) {ptr : Word} (grant : ReadGrant m s scope ptr 8)
    (rn : regidx) (read : (rX_bits rn).run t = .ok ptr t) :
    (vmem_read rn 0 8 (.Load .Data) false false false).run t = .ok (.Ok (mappedBytes m ptr 8)) t := by
  obtain ⟨status, atStatus, mprv⟩ := lease.mstatus
  obtain ⟨mode, entryMode⟩ := lease.translationMode
  have atStatus' : t.regs.get? .mstatus = some status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user : t.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans lease.user
  have ram := platform.transport _ _ _ _ _ frame.1 frame.2 grant.scope grant.ram
  have unm := platform.transformLoad _ _ _ frame.1 grant.unmasked
  have access := registerWordRead rn read (off := 0) (by simpa using unm) status mode
    atStatus' mprv user (platform.userMode _ _ _ frame.1 entryMode) (by simpa using ram) (by simpa using grant.aligned)
  simpa using access

private theorem readHalfWord {m : LinuxMapping} {s t : RAMMachine} {scope footprint}
    (platform : StableOrdinaryRAM s m footprint scope) (lease : OrdinaryWordWrite s output physical)
    (frame : ProtectedFrame footprint s t) {ptr off : Word} (grant : ReadGrant m s scope (ptr + off) 4)
    (rn : regidx) (read : (rX_bits rn).run t = .ok ptr t) :
    (vmem_read rn off 4 (.Load .Data) false false false).run t = .ok (.Ok (mappedBytes m (ptr + off) 4)) t := by
  obtain ⟨status, atStatus, mprv⟩ := lease.mstatus
  obtain ⟨mode, entryMode⟩ := lease.translationMode
  have atStatus' : t.regs.get? .mstatus = some status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user : t.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans lease.user
  have ram := platform.transport _ _ _ _ _ frame.1 frame.2 grant.scope grant.ram
  have unm := platform.transformLoad _ _ _ frame.1 grant.unmasked
  exact registerWidth4Read rn read unm status mode atStatus' mprv user
    (platform.userMode _ _ _ frame.1 entryMode) ram grant.aligned

private theorem loadWord (s : RAMMachine) (src dst : regidx) (value : Word) (reg : Register)
    (width64 : RegisterType reg = BitVec 64)
    (write : (wX_bits dst value).run s = .ok () (put s reg (width64.symm ▸ value)))
    (read : (vmem_read src 0 8 (.Load .Data) false false false).run s = .ok (.Ok value) s) :
    (execute_LOAD 0 src dst false 8).run s = .ok (.Retire_Success ()) (put s reg (width64.symm ▸ value)) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits _ (extend_value false value) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  have same : extend_value (k_n := 64) false value = value := by
    simp [extend_value, sign_extend, Sail.BitVec.signExtend]
  rw [same, run_bind, write]
  rfl

private theorem loadHalfWord (s : RAMMachine) (src dst : regidx) (imm : BitVec 12) (value : BitVec 32)
    (reg : Register) (width64 : RegisterType reg = BitVec 64)
    (write : (wX_bits dst (value.setWidth 64)).run s = .ok () (put s reg (width64.symm ▸ value.setWidth 64)))
    (read : (vmem_read src (sign_extend (m := 64) imm) 4 (.Load .Data) false false false).run s = .ok (.Ok value) s) :
    (execute_LOAD imm src dst true 4).run s =
      .ok (.Retire_Success ()) (put s reg (width64.symm ▸ value.setWidth 64)) := by
  have width : ((PreSail.assert (4 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits _ (extend_value true value) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  have same : extend_value (k_n := 32) true value = value.setWidth 64 := rfl
  rw [same, run_bind, write]
  rfl

private theorem branchNE (s : RAMMachine) (pc target lhs rhs : Word) (imm : BitVec 13)
    (rs1 rs2 : regidx) (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits rs1).run s = .ok lhs s) (right : (rX_bits rs2).run s = .ok rhs s)
    (dest : pc + sign_extend (m := 64) imm = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm rs2 rs1 .BNE).run s = .ok (.Retire_Success ())
      (if lhs ≠ rhs then put s .nextPC target else s) := by
  have jump := permit_jump s target aligned compressed
  by_cases eq : lhs = rhs <;> simp [execute_BTYPE, run_bind, left, right, bne, eq,
    run_pure, run_read s .PC pc atPC, dest, jump, RETIRE_SUCCESS]

private theorem branchGE (s : RAMMachine) (pc target lhs rhs : Word) (imm : BitVec 13)
    (rs1 rs2 : regidx) (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits rs1).run s = .ok lhs s) (right : (rX_bits rs2).run s = .ok rhs s)
    (dest : pc + sign_extend (m := 64) imm = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm rs2 rs1 .BGEU).run s = .ok (.Retire_Success ())
      (if lhs.toNat < rhs.toNat then s else put s .nextPC target) := by
  have jump := permit_jump s target aligned compressed
  have cmd : zopz0zKzJ_u lhs rhs = decide (¬ lhs.toNat < rhs.toNat) := by
    simp only [zopz0zKzJ_u, Sail.BitVec.toNatInt]
    change decide ((rhs.toNat : Int) ≤ (lhs.toNat : Int)) = _
    apply Bool.eq_iff_iff.mpr
    simp <;> omega
  by_cases lt : lhs.toNat < rhs.toNat <;>
    simp [execute_BTYPE, run_bind, left, right, cmd, lt, run_pure, run_read s .PC pc atPC, dest, jump, RETIRE_SUCCESS]

private theorem execute_store64 (s t : RAMMachine) (data : BitVec 64)
    (read : (rX_bits (r 17)).run s = .ok data s)
    (write : (vmem_write (r 15) 0 8 data (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE 0 (r 17) (r 15) 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = data := by
    change (data.extractLsb' 0 64).setWidth 64 = data
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    simp
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl

/-- Eight-byte ordinary-RAM store through Sail's translation/write path.
The pinned sibling adapter supplies the explicit platform write lease. -/
private theorem store64_mapped (s : RAMMachine) (address physical data : BitVec 64)
    (ram : Quic.RISCV64.WordRAM.OrdinaryWordWrite s address physical)
    (aligned : address.toNat % 8 = 0)
    (pointer : s.regs.get? .x15 = some address)
    (source : s.regs.get? .x17 = some data) :
    (execute_STORE 0 (r 17) (r 15) 8).run s =
      .ok (.Retire_Success ()) (Quic.RISCV64.WordRAM.patchWord s physical data) := by
  have rp : (rX_bits (r 15)).run s = .ok address s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x15 address pointer]
  have rd : (rX_bits (r 17)).run s = .ok data s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x17 data source]
  have unm := ram.unmasked
  have writes := Quic.RISCV64.WordRAM.virtualWordWrite ram aligned data
  have access : (vmem_write (r 15) 0 8 data (.Store .Data) false false false).run s =
      .ok (.Ok true) (Quic.RISCV64.WordRAM.patchWord s physical data) := by
    change (rX_bits (.Regidx 15#5)).run s = .ok address s at rp
    simp only [EStateM.run] at rp unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, rp, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  exact execute_store64 s _ data rd access



private theorem widthOfInt (x : Int) (small large : Nat) (dvd : (2 ^ small : Nat) ∣ 2 ^ large) :
    (BitVec.ofInt large x).setWidth small = BitVec.ofInt small x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have nonneg := Int.emod_nonneg x (show ((2 ^ large : Nat) : Int) ≠ 0 by
    exact_mod_cast (Nat.ne_of_gt (Nat.two_pow_pos large)))
  have smallDvd : ((2 ^ small : Nat) : Int) ∣ ((2 ^ large : Nat) : Int) := by
    obtain ⟨k, h⟩ := dvd
    exact ⟨k, by exact_mod_cast h⟩
  have key := congrArg Int.toNat (Int.emod_emod_of_dvd x smallDvd)
  rw [Int.toNat_emod (hx := nonneg) (hy := Int.natCast_nonneg _)] at key
  exact key

private theorem lowMul (v w : Address) :
    mult_to_bits_half .Signed .Signed v w .Low = v * w := by
  change ((BitVec.ofInt 129 (v.toInt * w.toInt)).extractLsb' 0 128).extractLsb' 0 64 = _
  simp only [← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  rw [widthOfInt _ 128 129 (by decide), widthOfInt _ 64 128 (by decide), BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt]

private def stage (s : RAMMachine) (pc : Word) := put s .nextPC pc

private def writeAt (s : RAMMachine) (pc : Word) (reg : Register) (value : RegisterType reg) :=
  put (put (stage s pc) reg value) .PC pc

private def takeAt (s : RAMMachine) (fall next : Word) :=
  put (put (stage s fall) .nextPC next) .PC next

private theorem stageFrame {s t : RAMMachine} {footprint} (frame : ProtectedFrame footprint s t) (pc : Word) :
    ProtectedFrame footprint s (stage t pc) :=
  frame_trans frame (frame_put footprint t .nextPC pc (by simp [ScratchRegister]))

private theorem writeFrame {s t : RAMMachine} {footprint} (frame : ProtectedFrame footprint s t)
    (pc : Word) (reg : Register) (value : RegisterType reg) (scratch : ScratchRegister reg) :
    ProtectedFrame footprint s (writeAt t pc reg value) :=
  frame_trans (stageFrame frame pc) (frame_trans (frame_put _ _ _ _ scratch)
    (frame_put _ _ _ _ (by simp [ScratchRegister])))

private theorem takeFrame {s t : RAMMachine} {footprint} (frame : ProtectedFrame footprint s t)
    (fall next : Word) : ProtectedFrame footprint s (takeAt t fall next) :=
  frame_trans (stageFrame (stageFrame frame fall) next) (frame_put _ _ _ _ (by simp [ScratchRegister]))

private theorem lowBits (h : Word) : (h <<< (32 : Nat)) >>> (32 : Nat) = BitVec.ofNat 64 (index h) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    BitVec.toNat_setWidth, index, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [show 2^64 = 2^32 * 2^32 by decide, Nat.mul_comm h.toNat,
    Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ (by decide)]
  omega

private theorem indexNat (h : Word) : (BitVec.ofNat 64 (index h)).toNat = index h := by
  have bound : index h < 2^64 := Nat.lt_trans
    (show (h.setWidth 32).toNat < 2^32 from (h.setWidth 32).isLt) (by decide)
  exact Nat.mod_eq_of_lt bound

private theorem highBits (h : Word) : (h >>> (32 : Nat)) = (generation h).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have smaller := h.isLt
  simp [generation, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  omega

private theorem eqWidth (a b : BitVec 32) : a.setWidth 64 = b.setWidth 64 ↔ a = b := by
  simp [BitVec.toNat_eq, BitVec.toNat_setWidth]
  have ha := a.isLt
  have hb := b.isLt
  omega

macro "concrete_slot_site" : tactic =>
  `(tactic| simp only [siteAt, decodedSites, List.getElem_cons_succ, List.getElem_cons_zero,
    Encoding.width, executeSite, expanded])

macro "run_reg" : tactic =>
  `(tactic| simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read])


private theorem toAddress (base : Word) (i n : Nat) :
    sitePC base i + BitVec.ofNat 64 n = sitePC base (i + n) := by
  simp [sitePC, BitVec.ofNat_add, BitVec.add_assoc]

private theorem writeSite {m initial base footprint scope} (ctx : FetchContext m initial base footprint scope)
    (s : RAMMachine) (i : Fin decodedSites.length) (next : Word)
    (frame : ProtectedFrame footprint initial s) (pc : s.regs.get? .PC = some (sitePC base (siteAt i).1))
    (fall : sitePC base (siteAt i).1 + (siteAt i).2.1.width = next)
    (reg : Register) (value : RegisterType reg) (written : reg ≠ .nextPC)
    (effect : (executeSite (siteAt i).2.2).run (stage s next) = .ok (.Retire_Success ()) (put (stage s next) reg value)) :
    (retireFetched executeSite).run s = .ok true (writeAt s next reg value) := by
  apply retire_at m initial base footprint scope ctx s i _ next frame pc
  · rw [fall]
    exact effect
  · exact (read_put_other _ _ _ _ (Ne.symm written)).trans (read_put _ _ _)

private theorem branchSite {m initial base footprint scope} (ctx : FetchContext m initial base footprint scope)
    (s : RAMMachine) (i : Fin decodedSites.length) (fall next : Word)
    (frame : ProtectedFrame footprint initial s) (pc : s.regs.get? .PC = some (sitePC base (siteAt i).1))
    (afterPC : sitePC base (siteAt i).1 + (siteAt i).2.1.width = fall)
    (effect : (executeSite (siteAt i).2.2).run (stage s fall) = .ok (.Retire_Success ())
      (put (stage s fall) .nextPC next)) :
    (retireFetched executeSite).run s = .ok true (takeAt s fall next) := by
  apply retire_at m initial base footprint scope ctx s i _ next frame pc
  · rw [afterPC]
    exact effect
  · exact read_put _ _ _

private theorem nextPC_twice (s : RAMMachine) (next : Word) :
    put (put s .nextPC next) .nextPC next = put s .nextPC next := by
  unfold put
  congr 1
  apply Std.ExtDHashMap.ext_get?
  intro reg
  simp only [Std.ExtDHashMap.get?_insert]
  split <;> simp_all

private structure Replay where
  mapping : LinuxMapping
  initial : RAMMachine
  args : Arguments

private def Replay.addr (replay : Replay) : Nat → Word :=
  sitePC replay.args.base

private def Replay.H (replay : Replay) : Word :=
  handle replay.mapping replay.args

private def Replay.C (replay : Replay) : Word :=
  count replay.mapping replay.args

private def Replay.S (replay : Replay) : Word :=
  stride replay.mapping replay.args

private def Replay.T (replay : Replay) : Word :=
  table replay.mapping replay.args

private def Replay.projected (replay : Replay) : Word :=
  candidateAddr replay.mapping replay.args

private def Replay.gen (replay : Replay) : BitVec 32 :=
  mappedBytes replay.mapping (Replay.projected replay) 4

private def Replay.live (replay : Replay) : BitVec 32 :=
  mappedBytes replay.mapping ((Replay.projected replay) + 4) 4

private def Replay.off (replay : Replay) : Word :=
  candidate (Replay.T replay) (Replay.S replay) (Replay.H replay)

private def Replay.L (replay : Replay) : Word :=
  BitVec.ofNat 64 (index (Replay.H replay))

private def Replay.s0 (replay : Replay) : RAMMachine :=
  replay.initial

private def Replay.s1 (replay : Replay) : RAMMachine :=
  writeAt (Replay.s0 replay) ((Replay.addr replay) 2) .x13 (Replay.H replay)

private def Replay.s2 (replay : Replay) : RAMMachine :=
  writeAt (Replay.s1 replay) ((Replay.addr replay) 6) .x16 (Replay.C replay)

private def Replay.s3 (replay : Replay) : RAMMachine :=
  writeAt (Replay.s2 replay) ((Replay.addr replay) 10) .x17 ((Replay.H replay) <<< (32 : Nat))

private def Replay.s4 (replay : Replay) : RAMMachine :=
  writeAt (Replay.s3 replay) ((Replay.addr replay) 14) .x17 (Replay.L replay)

private def Replay.s5 (replay : Replay) : RAMMachine :=
  takeAt (Replay.s4 replay) ((Replay.addr replay) 18) (if InRange replay.mapping replay.args then (Replay.addr replay) 18 else (Replay.addr replay) 54)

private def Replay.s6 (replay : Replay) : RAMMachine :=
  writeAt (Replay.s5 replay) ((Replay.addr replay) 22) .x16 (Replay.S replay)

private def Replay.s7 (replay : Replay) : RAMMachine :=
  writeAt (Replay.s6 replay) ((Replay.addr replay) 26) .x17 ((Replay.L replay) * (Replay.S replay))

private def Replay.s8 (replay : Replay) : RAMMachine :=
  writeAt (Replay.s7 replay) ((Replay.addr replay) 30) .x16 (Replay.T replay)

private def Replay.s9 (replay : Replay) : RAMMachine :=
  writeAt (Replay.s8 replay) ((Replay.addr replay) 32) .x17 (Replay.off replay)

private def Replay.s10 (replay : Replay) : RAMMachine :=
  writeAt (Replay.s9 replay) ((Replay.addr replay) 36) .x16 (Replay.projected replay)

private def Replay.s11 (replay : Replay) : RAMMachine :=
  writeAt (Replay.s10 replay) ((Replay.addr replay) 40) .x5 ((Replay.gen replay).setWidth 64)

private def Replay.s12 (replay : Replay) : RAMMachine :=
  writeAt (Replay.s11 replay) ((Replay.addr replay) 42) .x13 ((generation (Replay.H replay)).setWidth 64)

private def Replay.s13 (replay : Replay) : RAMMachine :=
  takeAt (Replay.s12 replay) ((Replay.addr replay) 46) (if Current replay.mapping replay.args then (Replay.addr replay) 46 else (Replay.addr replay) 54)

private def Replay.s14 (replay : Replay) : RAMMachine :=
  writeAt (Replay.s13 replay) ((Replay.addr replay) 50) .x5 ((Replay.live replay).setWidth 64)

private def Replay.s15 (replay : Replay) : RAMMachine :=
  takeAt (Replay.s14 replay) ((Replay.addr replay) 54) (if Vacant replay.mapping replay.args then (Replay.addr replay) 54 else (Replay.addr replay) 56)

private def Replay.rejected (replay : Replay) : RAMMachine :=
  if InRange replay.mapping replay.args then if Current replay.mapping replay.args then (Replay.s15 replay) else (Replay.s13 replay) else (Replay.s5 replay)

private def Replay.accepted (replay : Replay) : Prop :=
  InRange replay.mapping replay.args ∧ Current replay.mapping replay.args ∧ ¬ Vacant replay.mapping replay.args

private instance (replay : Replay) : Decidable (Replay.accepted replay) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ ¬ _))

private def Replay.ready (replay : Replay) : RAMMachine :=
  if (Replay.accepted replay) then (Replay.s15 replay) else writeAt (Replay.rejected replay) ((Replay.addr replay) 56) .x17 0

private def Replay.stored (replay : Replay) : RAMMachine :=
  put (patchWord (stage (Replay.ready replay) ((Replay.addr replay) 60)) replay.args.physical (desired replay.mapping replay.args)) .PC ((Replay.addr replay) 60)

private def Replay.status (replay : Replay) : RAMMachine :=
  writeAt (Replay.stored replay) ((Replay.addr replay) 62) .x10 0

private def Replay.finished (replay : Replay) : RAMMachine :=
  takeAt (Replay.status replay) ((Replay.addr replay) 64) replay.args.target

private structure Grounded (replay : Replay) where
  footprint : Nat → Prop
  scope : Word → Nat → MemoryAccessType mem_payload → Prop
  ctx : Context replay.mapping replay.initial replay.args footprint scope

section
variable (replay : Replay) (ground : Grounded replay)
local notation "m" => replay.mapping
local notation "a" => replay.args
local notation "initial" => replay.initial
local notation "footprint" => ground.footprint
local notation "ctx" => ground.ctx
local notation "addr" => Replay.addr replay
local notation "H" => Replay.H replay
local notation "C" => Replay.C replay
local notation "S" => Replay.S replay
local notation "T" => Replay.T replay
local notation "projected" => Replay.projected replay
local notation "gen" => Replay.gen replay
local notation "live" => Replay.live replay
local notation "candidateOffset" => Replay.off replay
local notation "L" => Replay.L replay
local notation "s0" => Replay.s0 replay
local notation "s1" => Replay.s1 replay
local notation "s2" => Replay.s2 replay
local notation "s3" => Replay.s3 replay
local notation "s4" => Replay.s4 replay
local notation "s5" => Replay.s5 replay
local notation "s6" => Replay.s6 replay
local notation "s7" => Replay.s7 replay
local notation "s8" => Replay.s8 replay
local notation "s9" => Replay.s9 replay
local notation "s10" => Replay.s10 replay
local notation "s11" => Replay.s11 replay
local notation "s12" => Replay.s12 replay
local notation "s13" => Replay.s13 replay
local notation "s14" => Replay.s14 replay
local notation "s15" => Replay.s15 replay
local notation "rejected" => Replay.rejected replay
local notation "accepted" => Replay.accepted replay
local notation "ready" => Replay.ready replay
local notation "stored" => Replay.stored replay
local notation "status" => Replay.status replay
local notation "finished" => Replay.finished replay

private theorem f0 : ProtectedFrame footprint initial s0 := frame_refl _ _

private theorem f1 : ProtectedFrame footprint initial s1 := writeFrame (f0 replay ground) _ .x13 _ (by simp [ScratchRegister])

private theorem f2 : ProtectedFrame footprint initial s2 := writeFrame (f1 replay ground) _ .x16 _ (by simp [ScratchRegister])

private theorem f3 : ProtectedFrame footprint initial s3 := writeFrame (f2 replay ground) _ .x17 _ (by simp [ScratchRegister])

private theorem f4 : ProtectedFrame footprint initial s4 := writeFrame (f3 replay ground) _ .x17 _ (by simp [ScratchRegister])

private theorem f5 : ProtectedFrame footprint initial s5 := takeFrame (f4 replay ground) _ _

private theorem f6 : ProtectedFrame footprint initial s6 := writeFrame (f5 replay ground) _ .x16 _ (by simp [ScratchRegister])

private theorem f7 : ProtectedFrame footprint initial s7 := writeFrame (f6 replay ground) _ .x17 _ (by simp [ScratchRegister])

private theorem f8 : ProtectedFrame footprint initial s8 := writeFrame (f7 replay ground) _ .x16 _ (by simp [ScratchRegister])

private theorem f9 : ProtectedFrame footprint initial s9 := writeFrame (f8 replay ground) _ .x17 _ (by simp [ScratchRegister])

private theorem f10 : ProtectedFrame footprint initial s10 := writeFrame (f9 replay ground) _ .x16 _ (by simp [ScratchRegister])

private theorem f11 : ProtectedFrame footprint initial s11 := writeFrame (f10 replay ground) _ .x5 _ (by simp [ScratchRegister])

private theorem f12 : ProtectedFrame footprint initial s12 := writeFrame (f11 replay ground) _ .x13 _ (by simp [ScratchRegister])

private theorem f13 : ProtectedFrame footprint initial s13 := takeFrame (f12 replay ground) _ _

private theorem f14 : ProtectedFrame footprint initial s14 := writeFrame (f13 replay ground) _ .x5 _ (by simp [ScratchRegister])

private theorem f15 : ProtectedFrame footprint initial s15 := takeFrame (f14 replay ground) _ _

private theorem cSlot : L * S + T = candidateOffset := by
    simp [Replay.L, Replay.off, candidate, slotOffset, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_comm]

private theorem stageReg (s : RAMMachine) (next : Word) (q : Register) (neq : q ≠ .nextPC) :
      (stage s next).regs.get? q = s.regs.get? q := read_put_other _ _ _ _ neq

include ground in
private theorem h1 : (retireFetched executeSite).run s0 = .ok true s1 := by
    apply writeSite ground.ctx.code s0 ⟨0, by decide⟩ (addr 2) (f0 replay ground) (by change (initial).regs.get? .PC = some (replay.args.base + 0#64); simpa using ground.ctx.pc) (toAddress _ 0 2) .x13 H (by decide)
    concrete_slot_site
    have read13 : (rX_bits (r 13)).run (stage s0 (addr 2)) = .ok replay.args.handlePtr (stage s0 (addr 2)) := by
      have atReg : (stage s0 (addr 2)).regs.get? .x13 = some replay.args.handlePtr := by
        simp [stage, writeAt, takeAt, Replay.s0, put, Std.ExtDHashMap.get?_insert, ground.ctx.handleReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ atReg]
    exact loadWord _ (r 13) (r 13) H .x13 rfl rfl
      (readWord ground.ctx.code.platform ground.ctx.outputLease (stageFrame (f0 replay ground) _) ground.ctx.handle (r 13) read13)

private theorem p1 : (s1).regs.get? .PC = some (addr 2) := read_put _ _ _

include ground in
private theorem h2 : (retireFetched executeSite).run s1 = .ok true s2 := by
    apply writeSite ground.ctx.code s1 ⟨1, by decide⟩ (addr 6) (f1 replay ground) (p1 replay) (toAddress _ 2 4) .x16 C (by decide)
    concrete_slot_site
    have read11 : (rX_bits (r 11)).run (stage s1 (addr 6)) = .ok replay.args.countPtr (stage s1 (addr 6)) := by
      have atReg : (stage s1 (addr 6)).regs.get? .x11 = some replay.args.countPtr := by
        simp [stage, writeAt, takeAt, Replay.s1, Replay.s0, put, Std.ExtDHashMap.get?_insert, ground.ctx.countReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x11 _ atReg]
    exact loadWord _ (r 11) (r 16) C .x16 rfl rfl
      (readWord ground.ctx.code.platform ground.ctx.outputLease (stageFrame (f1 replay ground) _) ground.ctx.count (r 11) read11)

private theorem p2 : (s2).regs.get? .PC = some (addr 6) := read_put _ _ _

include ground in
private theorem h3 : (retireFetched executeSite).run s2 = .ok true s3 := by
    apply writeSite ground.ctx.code s2 ⟨2, by decide⟩ (addr 10) (f2 replay ground) (p2 replay) (toAddress _ 6 4) .x17 (H <<< (32 : Nat)) (by decide)
    concrete_slot_site
    have read13 : (rX_bits (r 13)).run (stage s2 (addr 10)) = .ok H (stage s2 (addr 10)) := by
      have atReg : (stage s2 (addr 10)).regs.get? .x13 = some H := by
        simp [stage, writeAt, takeAt, Replay.s2, Replay.s1, Replay.s0, put, Std.ExtDHashMap.get?_insert]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ atReg]
    simp only [execute_SHIFTIOP, run_bind, run_pure, read13]
    rfl

private theorem p3 : (s3).regs.get? .PC = some (addr 10) := read_put _ _ _

include ground in
private theorem h4 : (retireFetched executeSite).run s3 = .ok true s4 := by
    apply writeSite ground.ctx.code s3 ⟨3, by decide⟩ (addr 14) (f3 replay ground) (p3 replay) (toAddress _ 10 4) .x17 L (by decide)
    concrete_slot_site
    have read17 : (rX_bits (r 17)).run (stage s3 (addr 14)) = .ok (H <<< (32 : Nat)) (stage s3 (addr 14)) := by
      have atReg : (stage s3 (addr 14)).regs.get? .x17 = some (H <<< (32 : Nat)) := by
        simp [stage, writeAt, takeAt, Replay.s3, Replay.s2, Replay.s1, Replay.s0, put, Std.ExtDHashMap.get?_insert]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x17 _ atReg]
    simp only [execute_SHIFTIOP, run_bind, run_pure, read17]
    have reduced := lowBits H
    change _ = L at reduced
    rw [← reduced]
    rfl

private theorem p4 : (s4).regs.get? .PC = some (addr 14) := read_put _ _ _

include ground in
private theorem h5 : (retireFetched executeSite).run s4 = .ok true s5 := by
    apply branchSite ground.ctx.code s4 ⟨4, by decide⟩ (addr 18) _ (f4 replay ground) (p4 replay) (toAddress _ 14 4)
    concrete_slot_site
    let staged := stage s4 (addr 18)
    have atPC : staged.regs.get? .PC = some (addr 14) := (stageReg _ _ _ (by decide)).trans (p4 replay)
    have read17 : (rX_bits (r 17)).run staged = .ok L staged := by
      have atReg : staged.regs.get? .x17 = some L := by
        simp [staged, stage, writeAt, takeAt, Replay.s4, Replay.s3, Replay.s2, Replay.s1, Replay.s0, put, Std.ExtDHashMap.get?_insert]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x17 _ atReg]
    have read16 : (rX_bits (r 16)).run staged = .ok C staged := by
      have atReg : staged.regs.get? .x16 = some C := by
        simp [staged, stage, writeAt, takeAt, Replay.s4, Replay.s3, Replay.s2, Replay.s1, Replay.s0, put, Std.ExtDHashMap.get?_insert]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x16 _ atReg]
    have aligned : Sail.BitVec.access (addr 54) 0 = 0#1 := (ground.ctx.code.atSites ⟨15, by decide⟩).1
    have effect := branchGE staged (addr 14) (addr 54) L C 40 (r 17) (r 16)
      atPC read17 read16 (toAddress _ 14 40) aligned (zca_of_frame (stageFrame (f4 replay ground) _) ground.ctx.code.misa)
    have consistent : ((L).toNat < (C).toNat) = InRange m a := by
      rw [show (L).toNat = index H from indexNat H]
      rfl
    by_cases condition : InRange m a
    · have take : (L).toNat < (C).toNat := consistent.symm ▸ condition
      simpa [staged, stage, condition, take, nextPC_twice] using effect
    · have take : ¬ (L).toNat < (C).toNat := consistent.symm ▸ condition
      simpa [staged, stage, condition, take, nextPC_twice] using effect

private theorem p5 : (s5).regs.get? .PC = some (if InRange m a then addr 18 else addr 54) := read_put _ _ _

include ground in
private theorem h6 (inside : InRange m a) : (retireFetched executeSite).run s5 = .ok true s6 := by
    apply writeSite ground.ctx.code s5 ⟨5, by decide⟩ (addr 22) (f5 replay ground) (by simpa [inside] using (p5 replay)) (toAddress _ 18 4) .x16 S (by decide)
    concrete_slot_site
    have read12 : (rX_bits (r 12)).run (stage s5 (addr 22)) = .ok replay.args.stridePtr (stage s5 (addr 22)) := by
      have atReg : (stage s5 (addr 22)).regs.get? .x12 = some replay.args.stridePtr := by
        simp [stage, writeAt, takeAt, Replay.s5, Replay.s4, Replay.s3, Replay.s2, Replay.s1, Replay.s0, put, Std.ExtDHashMap.get?_insert, ground.ctx.strideReg, inside]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ atReg]
    exact loadWord _ (r 12) (r 16) S .x16 rfl rfl
      (readWord ground.ctx.code.platform ground.ctx.outputLease (stageFrame (f5 replay ground) _) ground.ctx.stride (r 12) read12)

private theorem p6 : (s6).regs.get? .PC = some (addr 22) := read_put _ _ _

include ground in
private theorem h7 : (retireFetched executeSite).run s6 = .ok true s7 := by
    apply writeSite ground.ctx.code s6 ⟨6, by decide⟩ (addr 26) (f6 replay ground) (p6 replay) (toAddress _ 22 4) .x17 (L * S) (by decide)
    concrete_slot_site
    have read16 : (rX_bits (r 16)).run (stage s6 (addr 26)) = .ok S (stage s6 (addr 26)) := by
      have atReg : (stage s6 (addr 26)).regs.get? .x16 = some S := by
        simp [stage, writeAt, takeAt, Replay.s6, Replay.s5, Replay.s4, Replay.s3, Replay.s2, Replay.s1, Replay.s0, put, Std.ExtDHashMap.get?_insert]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x16 _ atReg]
    have read17 : (rX_bits (r 17)).run (stage s6 (addr 26)) = .ok L (stage s6 (addr 26)) := by
      have atReg : (stage s6 (addr 26)).regs.get? .x17 = some L := by
        simp [stage, writeAt, takeAt, Replay.s6, Replay.s5, Replay.s4, Replay.s3, Replay.s2, Replay.s1, Replay.s0, put, Std.ExtDHashMap.get?_insert]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x17 _ atReg]
    simp only [execute_MUL, run_bind, read17, read16, mul_op.signed_rs1,
      mul_op.signed_rs2, mul_op.result_part, run_pure]
    erw [lowMul]
    rfl

private theorem p7 : (s7).regs.get? .PC = some (addr 26) := read_put _ _ _

include ground in
private theorem h8 : (retireFetched executeSite).run s7 = .ok true s8 := by
    apply writeSite ground.ctx.code s7 ⟨7, by decide⟩ (addr 30) (f7 replay ground) (p7 replay) (toAddress _ 26 4) .x16 T (by decide)
    concrete_slot_site
    have read10 : (rX_bits (r 10)).run (stage s7 (addr 30)) = .ok replay.args.tablePtr (stage s7 (addr 30)) := by
      have atReg : (stage s7 (addr 30)).regs.get? .x10 = some replay.args.tablePtr := by
        simp [stage, writeAt, takeAt, Replay.s7, Replay.s6, Replay.s5, Replay.s4, Replay.s3, Replay.s2, Replay.s1, Replay.s0, put, Std.ExtDHashMap.get?_insert, ground.ctx.tableReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ atReg]
    exact loadWord _ (r 10) (r 16) T .x16 rfl rfl
      (readWord ground.ctx.code.platform ground.ctx.outputLease (stageFrame (f7 replay ground) _) ground.ctx.table (r 10) read10)

private theorem p8 : (s8).regs.get? .PC = some (addr 30) := read_put _ _ _

include ground in
private theorem h9 : (retireFetched executeSite).run s8 = .ok true s9 := by
    apply writeSite ground.ctx.code s8 ⟨8, by decide⟩ (addr 32) (f8 replay ground) (p8 replay) (toAddress _ 30 2) .x17 candidateOffset (by decide)
    concrete_slot_site
    have read16 : (rX_bits (r 16)).run (stage s8 (addr 32)) = .ok T (stage s8 (addr 32)) := by
      have atReg : (stage s8 (addr 32)).regs.get? .x16 = some T := by
        simp [stage, writeAt, takeAt, Replay.s8, Replay.s7, Replay.s6, Replay.s5, Replay.s4, Replay.s3, Replay.s2, Replay.s1, Replay.s0, put, Std.ExtDHashMap.get?_insert]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x16 _ atReg]
    have read17 : (rX_bits (r 17)).run (stage s8 (addr 32)) = .ok (L * S) (stage s8 (addr 32)) := by
      have atReg : (stage s8 (addr 32)).regs.get? .x17 = some (L * S) := by
        simp [stage, writeAt, takeAt, Replay.s8, Replay.s7, Replay.s6, Replay.s5, Replay.s4, Replay.s3, Replay.s2, Replay.s1, Replay.s0, put, Std.ExtDHashMap.get?_insert]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x17 _ atReg]
    simp only [execute_RTYPE, run_bind, run_pure, read16, read17]
    rw [← (cSlot replay)]
    rfl

private theorem p9 : (s9).regs.get? .PC = some (addr 32) := read_put _ _ _

include ground in
private theorem h10 : (retireFetched executeSite).run s9 = .ok true s10 := by
    apply writeSite ground.ctx.code s9 ⟨9, by decide⟩ (addr 36) (f9 replay ground) (p9 replay) (toAddress _ 32 4) .x16 projected (by decide)
    concrete_slot_site
    have read14 : (rX_bits (r 14)).run (stage s9 (addr 36)) = .ok replay.args.state (stage s9 (addr 36)) := by
      have atReg : (stage s9 (addr 36)).regs.get? .x14 = some replay.args.state := by
        simp [stage, writeAt, takeAt, Replay.s9, Replay.s8, Replay.s7, Replay.s6, Replay.s5, Replay.s4, Replay.s3, Replay.s2, Replay.s1, Replay.s0, put, Std.ExtDHashMap.get?_insert, ground.ctx.stateReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x14 _ atReg]
    have read17 : (rX_bits (r 17)).run (stage s9 (addr 36)) = .ok candidateOffset (stage s9 (addr 36)) := by
      have atReg : (stage s9 (addr 36)).regs.get? .x17 = some candidateOffset := by
        simp [stage, writeAt, takeAt, Replay.s9, Replay.s8, Replay.s7, Replay.s6, Replay.s5, Replay.s4, Replay.s3, Replay.s2, Replay.s1, Replay.s0, put, Std.ExtDHashMap.get?_insert]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x17 _ atReg]
    simp only [execute_RTYPE, run_bind, run_pure, read14, read17]
    rfl

private theorem p10 : (s10).regs.get? .PC = some (addr 36) := read_put _ _ _

include ground in
private theorem h11 (inside : InRange m a) : (retireFetched executeSite).run s10 = .ok true s11 := by
    apply writeSite ground.ctx.code s10 ⟨10, by decide⟩ (addr 40) (f10 replay ground) (p10 replay) (toAddress _ 36 4) .x5 ((gen).setWidth 64) (by decide)
    concrete_slot_site
    have read16 : (rX_bits (r 16)).run (stage s10 (addr 40)) = .ok projected (stage s10 (addr 40)) := by
      have atReg : (stage s10 (addr 40)).regs.get? .x16 = some projected := by
        simp [stage, writeAt, takeAt, Replay.s10, Replay.s9, Replay.s8, Replay.s7, Replay.s6, Replay.s5, Replay.s4, Replay.s3, Replay.s2, Replay.s1, Replay.s0, put, Std.ExtDHashMap.get?_insert, inside]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x16 _ atReg]
    have zero : projected + (0 : Word) = projected := BitVec.add_zero projected
    have grant : ReadGrant m replay.initial ground.scope (projected + (0 : Word)) 4 := by
      rw [zero]
      exact ground.ctx.generation inside
    have access := readHalfWord ground.ctx.code.platform ground.ctx.outputLease
      (stageFrame (f10 replay ground) _) grant (r 16) read16
    rw [zero] at access
    exact loadHalfWord _ (r 16) (r 5) 0 gen .x5 rfl rfl access

private theorem p11 : (s11).regs.get? .PC = some (addr 40) := read_put _ _ _

include ground in
private theorem h12 : (retireFetched executeSite).run s11 = .ok true s12 := by
    apply writeSite ground.ctx.code s11 ⟨11, by decide⟩ (addr 42) (f11 replay ground) (p11 replay) (toAddress _ 40 2) .x13 ((generation H).setWidth 64) (by decide)
    concrete_slot_site
    have read13 : (rX_bits (r 13)).run (stage s11 (addr 42)) = .ok H (stage s11 (addr 42)) := by
      have atReg : (stage s11 (addr 42)).regs.get? .x13 = some H := by
        simp [stage, writeAt, takeAt, Replay.s11, Replay.s10, Replay.s9, Replay.s8, Replay.s7, Replay.s6, Replay.s5, Replay.s4, Replay.s3, Replay.s2, Replay.s1, Replay.s0, put, Std.ExtDHashMap.get?_insert]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ atReg]
    have src : r ((8 : BitVec 5) + BitVec.zeroExtend 5 (5 : BitVec 3)) = r 13 := rfl
    simp only [execute_SHIFTIOP, src, run_bind, run_pure, read13]
    rw [← highBits H]
    rfl

private theorem p12 : (s12).regs.get? .PC = some (addr 42) := read_put _ _ _

include ground in
private theorem h13 : (retireFetched executeSite).run s12 = .ok true s13 := by
    apply branchSite ground.ctx.code s12 ⟨12, by decide⟩ (addr 46) _ (f12 replay ground) (p12 replay) (toAddress _ 42 4)
    concrete_slot_site
    let staged := stage s12 (addr 46)
    have atPC : staged.regs.get? .PC = some (addr 42) := (stageReg _ _ _ (by decide)).trans (p12 replay)
    have read5 : (rX_bits (r 5)).run staged = .ok ((gen).setWidth 64) staged := by
      have atReg : staged.regs.get? .x5 = some ((gen).setWidth 64) := by
        simp [staged, stage, writeAt, takeAt, Replay.s12, Replay.s11, Replay.s10, Replay.s9, Replay.s8, Replay.s7, Replay.s6, Replay.s5, Replay.s4, Replay.s3, Replay.s2, Replay.s1, Replay.s0, put, Std.ExtDHashMap.get?_insert]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x5 _ atReg]
    have read13 : (rX_bits (r 13)).run staged = .ok ((generation H).setWidth 64) staged := by
      have atReg : staged.regs.get? .x13 = some ((generation H).setWidth 64) := by
        simp [staged, stage, writeAt, takeAt, Replay.s12, Replay.s11, Replay.s10, Replay.s9, Replay.s8, Replay.s7, Replay.s6, Replay.s5, Replay.s4, Replay.s3, Replay.s2, Replay.s1, Replay.s0, put, Std.ExtDHashMap.get?_insert]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ atReg]
    have aligned : Sail.BitVec.access (addr 54) 0 = 0#1 := (ground.ctx.code.atSites ⟨15, by decide⟩).1
    have effect := branchNE staged (addr 42) (addr 54) ((gen).setWidth 64) ((generation H).setWidth 64) 12 (r 5) (r 13)
      atPC read5 read13 (toAddress _ 42 12) aligned (zca_of_frame (stageFrame (f12 replay ground) _) ground.ctx.code.misa)
    have same : (((gen).setWidth 64 : Word) = (generation H).setWidth 64) ↔ Current m a := eqWidth _ _
    by_cases condition : Current m a
    · rw [if_neg (fun h => h (same.mpr condition))] at effect
      change (execute_BTYPE 12 (r 13) (r 5) .BNE).run staged =
        .ok (.Retire_Success ()) (put staged .nextPC (if Current m a then addr 46 else addr 54))
      rw [if_pos condition, show put staged .nextPC (addr 46) = staged from nextPC_twice s12 (addr 46)]
      exact effect
    · rw [if_pos (fun h => condition (same.mp h))] at effect
      change (execute_BTYPE 12 (r 13) (r 5) .BNE).run staged =
        .ok (.Retire_Success ()) (put staged .nextPC (if Current m a then addr 46 else addr 54))
      rw [if_neg condition]
      exact effect

private theorem p13 : (s13).regs.get? .PC = some (if Current m a then addr 46 else addr 54) := read_put _ _ _

include ground in
private theorem h14 (same : Current m a) (inside : InRange m a) : (retireFetched executeSite).run s13 = .ok true s14 := by
    apply writeSite ground.ctx.code s13 ⟨13, by decide⟩ (addr 50) (f13 replay ground) (by simpa [same] using (p13 replay)) (toAddress _ 46 4) .x5 ((live).setWidth 64) (by decide)
    concrete_slot_site
    have read16 : (rX_bits (r 16)).run (stage s13 (addr 50)) = .ok projected (stage s13 (addr 50)) := by
      have atReg : (stage s13 (addr 50)).regs.get? .x16 = some projected := by
        simp [stage, writeAt, takeAt, Replay.s13, Replay.s12, Replay.s11, Replay.s10, Replay.s9, Replay.s8, Replay.s7, Replay.s6, Replay.s5, Replay.s4, Replay.s3, Replay.s2, Replay.s1, Replay.s0, put, Std.ExtDHashMap.get?_insert, inside, same]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x16 _ atReg]
    have grant : ReadGrant m replay.initial ground.scope (projected + (4 : Word)) 4 :=
      ground.ctx.inUse inside same
    have access := readHalfWord ground.ctx.code.platform ground.ctx.outputLease
      (stageFrame (f13 replay ground) _) grant (r 16) read16
    exact loadHalfWord _ (r 16) (r 5) 4 live .x5 rfl rfl access

private theorem p14 : (s14).regs.get? .PC = some (addr 50) := read_put _ _ _

include ground in
private theorem h15 : (retireFetched executeSite).run s14 = .ok true s15 := by
    apply branchSite ground.ctx.code s14 ⟨14, by decide⟩ (addr 54) _ (f14 replay ground) (p14 replay) (toAddress _ 50 4)
    concrete_slot_site
    let staged := stage s14 (addr 54)
    have atPC : staged.regs.get? .PC = some (addr 50) := (stageReg _ _ _ (by decide)).trans (p14 replay)
    have read5 : (rX_bits (r 5)).run staged = .ok ((live).setWidth 64) staged := by
      have atReg : staged.regs.get? .x5 = some ((live).setWidth 64) := by
        simp [staged, stage, writeAt, takeAt, Replay.s14, Replay.s13, Replay.s12, Replay.s11, Replay.s10, Replay.s9, Replay.s8, Replay.s7, Replay.s6, Replay.s5, Replay.s4, Replay.s3, Replay.s2, Replay.s1, Replay.s0, put, Std.ExtDHashMap.get?_insert]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x5 _ atReg]
    have read0 : (rX_bits (r 0)).run staged = .ok 0 staged := by
      rfl
    have aligned : Sail.BitVec.access (addr 56) 0 = 0#1 := (ground.ctx.code.atSites ⟨16, by decide⟩).1
    have effect := branchNE staged (addr 50) (addr 56) ((live).setWidth 64) 0 6 (r 5) (r 0)
      atPC read5 read0 (toAddress _ 50 6) aligned (zca_of_frame (stageFrame (f14 replay ground) _) ground.ctx.code.misa)
    have empty : (((live).setWidth 64 : Word) = 0) ↔ Vacant m a := eqWidth live 0
    by_cases condition : Vacant m a
    · rw [if_neg (fun h => h (empty.mpr condition))] at effect
      change (execute_BTYPE 6 (r 0) (r 5) .BNE).run staged =
        .ok (.Retire_Success ()) (put staged .nextPC (if Vacant m a then addr 54 else addr 56))
      rw [if_pos condition, show put staged .nextPC (addr 54) = staged from nextPC_twice s14 (addr 54)]
      exact effect
    · rw [if_pos (fun h => condition (empty.mp h))] at effect
      change (execute_BTYPE 6 (r 0) (r 5) .BNE).run staged =
        .ok (.Retire_Success ()) (put staged .nextPC (if Vacant m a then addr 54 else addr 56))
      rw [if_neg condition]
      exact effect

private theorem p15 : (s15).regs.get? .PC = some (if Vacant m a then addr 54 else addr 56) := read_put _ _ _

end

private theorem retirePath_step {initial next : RAMMachine} (base : Word) (off : Nat)
    (rest : List Nat) (pc : initial.regs.get? .PC = some (sitePC base off))
    (step : (retireFetched executeSite).run initial = .ok true next) :
    (retirePath base (off :: rest)).run initial = (retirePath base rest).run next := by
  have atPC : (get_arch_pc ()).run initial = .ok (sitePC base off) initial :=
    run_read _ .PC _ pc
  simp only [retirePath, run_bind, atPC, if_pos rfl, ↓reduceIte, step]

theorem audited : AuditedExpected := by
  intro m initial a footprint scope ctx
  let replay : Replay := ⟨m, initial, a⟩
  let ground : Grounded replay := ⟨footprint, scope, ctx⟩
  let addr := Replay.addr replay
  let H := Replay.H replay
  let C := Replay.C replay
  let S := Replay.S replay
  let T := Replay.T replay
  let projected := Replay.projected replay
  let gen := Replay.gen replay
  let live := Replay.live replay
  let off := Replay.off replay
  let L := Replay.L replay
  let s0 := Replay.s0 replay
  let s1 := Replay.s1 replay
  let s2 := Replay.s2 replay
  let s3 := Replay.s3 replay
  let s4 := Replay.s4 replay
  let s5 := Replay.s5 replay
  let s6 := Replay.s6 replay
  let s7 := Replay.s7 replay
  let s8 := Replay.s8 replay
  let s9 := Replay.s9 replay
  let s10 := Replay.s10 replay
  let s11 := Replay.s11 replay
  let s12 := Replay.s12 replay
  let s13 := Replay.s13 replay
  let s14 := Replay.s14 replay
  let s15 := Replay.s15 replay
  let rejected := Replay.rejected replay
  let accepted := Replay.accepted replay
  let ready := Replay.ready replay
  let stored := Replay.stored replay
  let status := Replay.status replay
  let finished := Replay.finished replay
  have f0 := f0 replay ground
  have f1 := f1 replay ground
  have f2 := f2 replay ground
  have f3 := f3 replay ground
  have f4 := f4 replay ground
  have f5 := f5 replay ground
  have f6 := f6 replay ground
  have f7 := f7 replay ground
  have f8 := f8 replay ground
  have f9 := f9 replay ground
  have f10 := f10 replay ground
  have f11 := f11 replay ground
  have f12 := f12 replay ground
  have f13 := f13 replay ground
  have f14 := f14 replay ground
  have f15 := f15 replay ground
  have p1 := p1 replay
  have h1 := h1 replay ground
  have p2 := p2 replay
  have h2 := h2 replay ground
  have p3 := p3 replay
  have h3 := h3 replay ground
  have p4 := p4 replay
  have h4 := h4 replay ground
  have p5 := p5 replay
  have h5 := h5 replay ground
  have p6 := p6 replay
  have h6 := h6 replay ground
  have p7 := p7 replay
  have h7 := h7 replay ground
  have p8 := p8 replay
  have h8 := h8 replay ground
  have p9 := p9 replay
  have h9 := h9 replay ground
  have p10 := p10 replay
  have h10 := h10 replay ground
  have p11 := p11 replay
  have h11 := h11 replay ground
  have p12 := p12 replay
  have h12 := h12 replay ground
  have p13 := p13 replay
  have h13 := h13 replay ground
  have p14 := p14 replay
  have h14 := h14 replay ground
  have p15 := p15 replay
  have h15 := h15 replay ground
  have stageReg := stageReg
  have rf : ProtectedFrame footprint initial rejected := by
    change ProtectedFrame footprint initial
      (if InRange replay.mapping replay.args then
        if Current replay.mapping replay.args then s15 else s13
        else s5)
    by_cases inside : InRange replay.mapping replay.args
    · rw [if_pos inside]
      by_cases same : Current replay.mapping replay.args
      · rw [if_pos same]
        exact f15
      · rw [if_neg same]
        exact f13
    · rw [if_neg inside]
      exact f5
  have fready : ProtectedFrame footprint initial ready := by
    by_cases ok : Replay.accepted replay
    · simpa [ready, ok, Replay.ready] using f15
    · simp only [ready, ok, ↓reduceIte, Replay.ready]
      exact writeFrame rf _ .x17 _ (by simp [ScratchRegister])
  have ref : desired replay.mapping replay.args = if accepted then off else 0 := by
    change (if InRange replay.mapping replay.args then
      if Current replay.mapping replay.args ∧ ¬ Vacant replay.mapping replay.args then some off else none
      else none).getD 0 = _
    by_cases inside : InRange replay.mapping replay.args <;> by_cases same : Current replay.mapping replay.args <;> by_cases empty : Vacant replay.mapping replay.args <;>
      simp [accepted, Replay.accepted, inside, same, empty]
  have readyPC : ready.regs.get? .PC = some (addr 56) := by
    by_cases ok : Replay.accepted replay
    · have occupied := ok.2.2
      simpa [ready, ok, occupied, Replay.ready] using p15
    · simp only [ready, ok, ↓reduceIte, Replay.ready]
      exact read_put _ _ _
  have readyOffset : ready.regs.get? .x17 = some (desired replay.mapping replay.args) := by
    rw [ref]
    change (Replay.ready replay).regs.get? .x17 = some (if Replay.accepted replay then Replay.off replay else 0)
    by_cases ok : Replay.accepted replay <;>
      simp [Replay.ready, ok, Replay.s15, Replay.s14, Replay.s13, Replay.s12, Replay.s11,
        Replay.s10, Replay.s9, writeAt, stage, takeAt, put, Std.ExtDHashMap.get?_insert]
  have readyDest : ready.regs.get? .x15 = some a.output := by
    have output : replay.initial.regs.get? .x15 = some replay.args.output := ctx.outputReg
    change (Replay.ready replay).regs.get? .x15 = some replay.args.output
    by_cases ok : Replay.accepted replay <;> by_cases inside : InRange replay.mapping replay.args <;>
      by_cases same : Current replay.mapping replay.args <;>
      simp [Replay.ready, ok, Replay.rejected, inside, same, Replay.s15, Replay.s14, Replay.s13,
        Replay.s12, Replay.s11, Replay.s10, Replay.s9, Replay.s8, Replay.s7, Replay.s6,
        Replay.s5, Replay.s4, Replay.s3, Replay.s2, Replay.s1, Replay.s0, writeAt, stage,
        takeAt, put, Std.ExtDHashMap.get?_insert, output]
  have patchedReg (u : RAMMachine) (phys v : Word) (reg : Register) :
      (patchWord u phys v).regs.get? reg = u.regs.get? reg := by
    simp [patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide]
  have hStore : (retireFetched executeSite).run ready = .ok true stored := by
    have after := toAddress a.base 56 4
    apply retire_at m initial a.base footprint scope ctx.code ready ⟨16, by decide⟩
      (patchWord (stage ready (addr 60)) a.physical (desired replay.mapping replay.args)) (addr 60)
      fready readyPC
    · concrete_slot_site
      change (execute_STORE 0 (r 17) (r 15) 8).run (stage ready (addr 56 + 4)) = _
      rw [show (addr 56 + 4 : Word) = addr 60 from after]
      let u := stage ready (addr 60)
      have grant := ctx.write.transport initial u a.output a.physical (stageFrame fready _) ctx.outputLease
      exact store64_mapped u a.output a.physical (desired replay.mapping replay.args) grant ctx.outputAligned
        ((stageReg _ _ _ (by decide)).trans readyDest) ((stageReg _ _ _ (by decide)).trans readyOffset)
    · rw [patchedReg]
      exact read_put _ _ _
  have storeFrame : ProtectedFrame footprint initial stored :=
    frame_trans (stageFrame fready _) (frame_trans (frame_patchWord _ _ _ _ ctx.separate)
      (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have hStatus : (retireFetched executeSite).run stored = .ok true status := by
    exact writeSite ctx.code stored ⟨17, by decide⟩ (addr 62) storeFrame
      (read_put _ _ _) (toAddress _ 60 2) .x10 0 (by decide) rfl
  have fstatus : ProtectedFrame footprint initial status :=
    writeFrame storeFrame _ _ _ (by simp [ScratchRegister])
  have hReturn : (retireFetched executeSite).run status = .ok true finished := by
    apply branchSite ctx.code status ⟨18, by decide⟩ (addr 64) a.target fstatus
      (read_put _ _ _) (toAddress _ 62 2)
    let u := stage status (addr 64)
    have f : ProtectedFrame footprint initial u := stageFrame fstatus _
    have target : u.regs.get? .x1 = some a.target :=
      (f.1 .x1 (by simp [ScratchRegister])).symm.trans ctx.linkReg
    exact run_link_return u a.target (addr 64) target (read_put _ _ _) ctx.targetAligned
      (zca_of_frame f ctx.code.misa)
      (landing_disabled_of_frame f ctx.code.misa ctx.code.supervisor ctx.code.machine ctx.code.privilege)
  have hclear (u : RAMMachine) (frame : ProtectedFrame footprint initial u)
      (pc : u.regs.get? .PC = some (addr 54)) :
      (retireFetched executeSite).run u = .ok true (writeAt u (addr 56) .x17 0) :=
    writeSite ctx.code u ⟨15, by decide⟩ (addr 56) frame pc (toAddress _ 54 2) .x17 0 (by decide) rfl
  refine ⟨finished, ?_, ?_, ?_, ?_, ?_, read_put _ _ _, ?_⟩
  · change (retireSteps (executionPath replay.mapping replay.args).length).run (Replay.s0 replay) = .ok true finished
    by_cases inside : InRange replay.mapping replay.args
    · by_cases same : Current replay.mapping replay.args
      · by_cases empty : Vacant replay.mapping replay.args
        · have clean := hclear (Replay.s15 replay) f15 (by simpa [empty] using p15)
          have atStore : ready = writeAt (Replay.s15 replay) (addr 56) .x17 0 := by simp [ready, rejected, accepted, inside, same, empty, Replay.ready, Replay.rejected, Replay.accepted] <;> rfl
          have storeHere := hStore
          rw [atStore] at storeHere
          simp only [executionPath, inside, same, empty, ↓reduceIte, List.length_cons, List.length_append, List.length_nil]
          simp only [retireSteps, run_bind, h1, h2, h3, h4, h5, h6 inside, h7, h8, h9, h10, h11 inside,
            h12, h13, h14 same inside, h15, clean, storeHere, hStatus, hReturn, run_pure, if_true, ↓reduceIte] <;> rfl
        · have atStore : ready = Replay.s15 replay := by simp [ready, accepted, inside, same, empty, Replay.ready, Replay.accepted] <;> rfl
          have storeHere := hStore
          rw [atStore] at storeHere
          simp only [executionPath, inside, same, empty, ↓reduceIte, List.length_cons, List.length_append, List.length_nil]
          simp only [retireSteps, run_bind, h1, h2, h3, h4, h5, h6 inside, h7, h8, h9, h10, h11 inside,
            h12, h13, h14 same inside, h15, storeHere, hStatus, hReturn, run_pure, if_true, ↓reduceIte] <;> rfl
      · have clean := hclear (Replay.s13 replay) f13 (by simpa [same] using p13)
        have atStore : ready = writeAt (Replay.s13 replay) (addr 56) .x17 0 := by simp [ready, rejected, accepted, inside, same, Replay.ready, Replay.rejected, Replay.accepted] <;> rfl
        have storeHere := hStore
        rw [atStore] at storeHere
        simp only [executionPath, inside, same, ↓reduceIte, List.length_cons, List.length_append, List.length_nil]
        simp only [retireSteps, run_bind, h1, h2, h3, h4, h5, h6 inside, h7, h8, h9, h10, h11 inside,
          h12, h13, clean, storeHere, hStatus, hReturn, run_pure, if_true, ↓reduceIte] <;> rfl
    · have clean := hclear (Replay.s5 replay) f5 (by simpa [inside] using p5)
      have atStore : ready = writeAt (Replay.s5 replay) (addr 56) .x17 0 := by simp [ready, rejected, accepted, inside, Replay.ready, Replay.rejected, Replay.accepted] <;> rfl
      have storeHere := hStore
      rw [atStore] at storeHere
      simp only [executionPath, inside, ↓reduceIte, List.length_cons, List.length_append, List.length_nil]
      simp only [retireSteps, run_bind, h1, h2, h3, h4, h5, clean, storeHere, hStatus, hReturn, run_pure, if_true, ↓reduceIte] <;> rfl
  · change (retirePath replay.args.base (executionPath replay.mapping replay.args)).run
      (Replay.s0 replay) = .ok true finished
    have at0 : (Replay.s0 replay).regs.get? .PC = some (Replay.addr replay 0) := by
      simpa [Replay.addr, sitePC, Replay.s0] using ctx.pc
    have at56 : ready.regs.get? .PC = some (Replay.addr replay 56) := readyPC
    have at60 : stored.regs.get? .PC = some (Replay.addr replay 60) := read_put _ _ _
    have at62 : status.regs.get? .PC = some (Replay.addr replay 62) := read_put _ _ _
    have forward {s t : RAMMachine} {off : Nat} (pc : s.regs.get? .PC = some (Replay.addr replay off))
        (step : (retireFetched executeSite).run s = .ok true t) (rest : List Nat) :
        (retirePath replay.args.base (off :: rest)).run s = (retirePath replay.args.base rest).run t :=
      retirePath_step _ _ _ pc step
    have start (tail : List Nat) :
        (retirePath replay.args.base (0 :: 2 :: 6 :: 10 :: 14 :: tail)).run (Replay.s0 replay) =
          (retirePath replay.args.base tail).run (Replay.s5 replay) := by
      rw [forward at0 h1, forward p1 h2, forward p2 h3, forward p3 h4, forward p4 h5]
    have checked (inside : InRange replay.mapping replay.args) (tail : List Nat) :
        (retirePath replay.args.base (18 :: 22 :: 26 :: 30 :: 32 :: 36 :: 40 :: 42 :: tail)).run (Replay.s5 replay) =
          (retirePath replay.args.base tail).run (Replay.s13 replay) := by
      have next : (Replay.s5 replay).regs.get? .PC = some (Replay.addr replay 18) := by simpa [inside] using p5
      rw [forward next (h6 inside), forward p6 h7, forward p7 h8, forward p8 h9, forward p9 h10,
        forward p10 (h11 inside), forward p11 h12, forward p12 h13]
    have finish : (retirePath replay.args.base [56, 60, 62]).run ready = .ok true finished := by
      rw [forward at56 hStore, forward at60 hStatus, forward at62 hReturn]
      exact run_pure _ _
    have clear {s : RAMMachine} (frame : ProtectedFrame footprint initial s)
        (pc : s.regs.get? .PC = some (Replay.addr replay 54))
        (next : ready = writeAt s (Replay.addr replay 56) .x17 0) :
        (retirePath replay.args.base [54, 56, 60, 62]).run s = .ok true finished := by
      rw [forward pc (hclear s frame pc), ← next]
      exact finish
    by_cases inside : InRange replay.mapping replay.args
    · by_cases same : Current replay.mapping replay.args
      · have at46 : (Replay.s13 replay).regs.get? .PC = some (Replay.addr replay 46) := by simpa [same] using p13
        by_cases empty : Vacant replay.mapping replay.args
        · simp only [executionPath, inside, same, empty, ↓reduceIte]
          change (retirePath replay.args.base [0,2,6,10,14,18,22,26,30,32,36,40,42,46,50,54,56,60,62]).run
            (Replay.s0 replay) = .ok true finished
          rw [start, checked inside, forward at46 (h14 same inside), forward p14 h15]
          exact clear f15 (by simpa [empty] using p15)
            (by simp [ready, Replay.ready, Replay.rejected, Replay.accepted, inside, same, empty] <;> rfl)
        · simp only [executionPath, inside, same, empty, ↓reduceIte]
          change (retirePath replay.args.base [0,2,6,10,14,18,22,26,30,32,36,40,42,46,50,56,60,62]).run
            (Replay.s0 replay) = .ok true finished
          rw [start, checked inside, forward at46 (h14 same inside), forward p14 h15]
          have next : ready = Replay.s15 replay := by simp [ready, Replay.ready, Replay.accepted, inside, same, empty]
          exact next ▸ finish
      · simp only [executionPath, inside, same, ↓reduceIte]
        change (retirePath replay.args.base [0,2,6,10,14,18,22,26,30,32,36,40,42,54,56,60,62]).run
          (Replay.s0 replay) = .ok true finished
        rw [start, checked inside]
        exact clear f13 (by simpa [same] using p13)
          (by simp [ready, Replay.ready, Replay.rejected, Replay.accepted, inside, same] <;> rfl)
    · simp only [executionPath, inside, ↓reduceIte]
      change (retirePath replay.args.base [0,2,6,10,14,54,56,60,62]).run (Replay.s0 replay) =
        .ok true finished
      rw [start]
      exact clear f5 (by simpa [inside] using p5)
        (by simp [ready, Replay.ready, Replay.rejected, Replay.accepted, inside] <;> rfl)
  · change Audited replay.mapping replay.args (Replay.s0 replay)
      (executionPath replay.mapping replay.args) finished
    have at0 : (Replay.s0 replay).regs.get? .PC = some (Replay.addr replay 0) := by
      simpa [Replay.addr, sitePC, Replay.s0] using ctx.pc
    have countPtr : (Replay.s1 replay).regs.get? .x11 = some a.countPtr := by
      simp [Replay.s1, Replay.s0, writeAt, stage, put, Std.ExtDHashMap.get?_insert]
      exact ctx.countReg
    have stridePtr : (Replay.s5 replay).regs.get? .x12 = some a.stridePtr := by
      simp [Replay.s5, Replay.s4, Replay.s3, Replay.s2, Replay.s1, Replay.s0, takeAt, writeAt,
        stage, put, Std.ExtDHashMap.get?_insert]
      exact ctx.strideReg
    have tablePtr : (Replay.s7 replay).regs.get? .x10 = some a.tablePtr := by
      simp [Replay.s7, Replay.s6, Replay.s5, Replay.s4, Replay.s3, Replay.s2, Replay.s1, Replay.s0,
        takeAt, writeAt, stage, put, Std.ExtDHashMap.get?_insert]
      exact ctx.tableReg
    have generationPtr : (Replay.s10 replay).regs.get? .x16 = some (Replay.projected replay) := by
      simp [Replay.s10, writeAt, put, Std.ExtDHashMap.get?_insert]
    have livePtr : (Replay.s13 replay).regs.get? .x16 = some (Replay.projected replay) := by
      simp [Replay.s13, Replay.s12, Replay.s11, takeAt, writeAt, stage, put,
        Std.ExtDHashMap.get?_insert, generationPtr]
    have first {tail} (rest : Audited replay.mapping replay.args (Replay.s5 replay) tail finished) :
        Audited replay.mapping replay.args (Replay.s0 replay) (0::2::6::10::14::tail) finished :=
      .next at0 ⟨_,ctx.handleReg,rfl,rfl⟩ h1
        (.next p1 ⟨_,countPtr,rfl,rfl⟩ h2
          (.next p2 ⟨rfl,rfl⟩ h3 (.next p3 ⟨rfl,rfl⟩ h4 (.next p4 ⟨rfl,rfl⟩ h5 rest))))
    have checked (inside : InRange replay.mapping replay.args) {tail}
        (rest : Audited replay.mapping replay.args (Replay.s13 replay) tail finished) :
        Audited replay.mapping replay.args (Replay.s5 replay)
          (18::22::26::30::32::36::40::42::tail) finished := by
      have next : (Replay.s5 replay).regs.get? .PC = some (Replay.addr replay 18) := by
        simpa [inside] using p5
      exact .next next ⟨_,stridePtr,rfl,rfl⟩ (h6 inside)
        (.next p6 ⟨rfl,rfl⟩ h7 (.next p7 ⟨_,tablePtr,rfl,rfl⟩ h8
          (.next p8 ⟨rfl,rfl⟩ h9 (.next p9 ⟨rfl,rfl⟩ h10
            (.next p10 ⟨_,generationPtr,rfl,rfl⟩ (h11 inside)
              (.next p11 ⟨rfl,rfl⟩ h12 (.next p12 ⟨rfl,rfl⟩ h13 rest)))))))
    have finish : Audited replay.mapping replay.args ready [56,60,62] finished :=
      .next readyPC ⟨_,readyDest,rfl,rfl⟩ hStore
        (.next (read_put _ _ _) ⟨rfl,rfl⟩ hStatus
          (.next (read_put _ _ _) ⟨rfl,rfl⟩ hReturn (.done _)))
    have clear {s : RAMMachine} (frame : ProtectedFrame footprint initial s)
        (pc : s.regs.get? .PC = some (Replay.addr replay 54))
        (next : ready = writeAt s (Replay.addr replay 56) .x17 0) :
        Audited replay.mapping replay.args s [54,56,60,62] finished :=
      .next pc ⟨rfl,rfl⟩ (hclear s frame pc) (by rw [← next]; exact finish)
    by_cases inside : InRange replay.mapping replay.args
    · by_cases same : Current replay.mapping replay.args
      · have at46 : (Replay.s13 replay).regs.get? .PC = some (Replay.addr replay 46) := by
          simpa [same] using p13
        by_cases empty : Vacant replay.mapping replay.args
        · simp only [executionPath, inside, same, empty, ↓reduceIte, List.cons_append, List.nil_append]
          refine first (checked inside (.next at46 ⟨_,livePtr,rfl,rfl⟩ (h14 same inside)
            (.next p14 ⟨rfl,rfl⟩ h15 ?_)))
          exact clear f15 (by simpa [empty] using p15)
            (by simp [ready, Replay.ready, Replay.rejected, Replay.accepted, inside, same, empty] <;> rfl)
        · simp only [executionPath, inside, same, empty, ↓reduceIte, List.cons_append, List.nil_append]
          refine first (checked inside (.next at46 ⟨_,livePtr,rfl,rfl⟩ (h14 same inside)
            (.next p14 ⟨rfl,rfl⟩ h15 ?_)))
          have eq : ready = Replay.s15 replay := by simp [ready, Replay.ready, Replay.accepted, inside, same, empty]
          rw [← eq]
          exact finish
      · simp only [executionPath, inside, same, ↓reduceIte, List.cons_append, List.nil_append]
        exact first (checked inside (clear f13 (by simpa [same] using p13)
          (by simp [ready, Replay.ready, Replay.rejected, Replay.accepted, inside, same] <;> rfl)))
    · simp only [executionPath, inside, ↓reduceIte, List.cons_append, List.nil_append]
      exact first (clear f5 (by simpa [inside] using p5)
        (by simp [ready, Replay.ready, Replay.rejected, Replay.accepted, inside] <;> rfl))
  · change (Replay.finished replay).mem =
      (patchWord replay.initial replay.args.physical (desired replay.mapping replay.args)).mem
    by_cases ok : Replay.accepted replay <;> by_cases inside : InRange replay.mapping replay.args <;>
      by_cases same : Current replay.mapping replay.args <;>
      simp only [Replay.finished, Replay.status, Replay.stored, Replay.ready, Replay.rejected, ok,
        inside, same, ↓reduceIte, Replay.s15, Replay.s14, Replay.s13, Replay.s12, Replay.s11,
        Replay.s10, Replay.s9, Replay.s8, Replay.s7, Replay.s6, Replay.s5, Replay.s4, Replay.s3,
        Replay.s2, Replay.s1, Replay.s0, writeAt, stage, takeAt, patchWord, patchRAM,
        show List.range 8 = [0,1,2,3,4,5,6,7] by decide, put] <;> rfl
  · simp [finished, status, writeAt, takeAt, stage, put, Std.ExtDHashMap.get?_insert, Replay.finished, Replay.status]
  · intro reg hpc hnext h5reg h10reg h13reg h16reg h17reg
    change (Replay.finished replay).regs.get? reg = replay.initial.regs.get? reg
    by_cases ok : Replay.accepted replay <;> by_cases inside : InRange replay.mapping replay.args <;>
      by_cases same : Current replay.mapping replay.args <;>
      simp only [Replay.finished, Replay.status, Replay.stored, Replay.ready, Replay.rejected, ok,
        inside, same, ↓reduceIte, Replay.s15, Replay.s14, Replay.s13, Replay.s12, Replay.s11,
        Replay.s10, Replay.s9, Replay.s8, Replay.s7, Replay.s6, Replay.s5, Replay.s4, Replay.s3,
        Replay.s2, Replay.s1, Replay.s0, writeAt, stage, takeAt, patchedReg,
        read_put_other _ _ _ _ hpc, read_put_other _ _ _ _ hnext, read_put_other _ _ _ _ h5reg,
        read_put_other _ _ _ _ h10reg, read_put_other _ _ _ _ h13reg, read_put_other _ _ _ _ h16reg,
        read_put_other _ _ _ _ h17reg] <;> rfl


theorem run : RunExpected := by
  intro m s a footprint scope h
  obtain ⟨t, steps, path, _, mem, status, pc, regs⟩ := audited m s a footprint scope h
  exact ⟨t, steps, path, mem, status, pc, regs⟩

end Quic.Slot.RISCV64
