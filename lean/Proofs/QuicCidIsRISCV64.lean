import Expected.QuicCidIsRISCV64
import Proofs.QuicEqualRISCV64RAM
import Proofs.RISCV64StableRAM

noncomputable section
namespace Quic.CidIs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Equal (address)
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private theorem decodeReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pause (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private theorem decodeWord (s : RAMMachine) (i : Site)
    (disabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards i.word).run s = .ok i.instr s := by
  cases i <;> unfold Site.word Site.instr encdec_backwards <;>
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decodeReg, pause, disabled, ↓reduceIte] <;> rfl

theorem fetched : FetchExpected := by
  intro mapping s pc i live
  have read := fetch_from_mapping pc i.lo i.hi live.atPC live.aligned (zca_enabled s live.misa)
    (initialFetchGranules_to_fetchGranules live.image)
  have long : isRVC i.lo = false := by cases i <;> decide +kernel
  have join : (i.hi ++ i.lo : BitVec 32) = i.word := by cases i <;> decide +kernel
  have pads := landing_pads_disabled s live.user
    (user_landing_disabled s live.misa live.supervisor live.machine)
  have expanded : Equal.RISCV64.expand i.instr = i.instr := by cases i <;> rfl
  simp only [Equal.RISCV64.fetchDecode, run_bind, read, long, Bool.false_eq_true, if_false, join,
    decodeWord s i pads, run_pure, expanded]

private theorem retire {mapping s pc i after target} (live : Live mapping s pc i)
    (exec : (Equal.RISCV64.scalar i.instr).run (stage s pc) = .ok (.Retire_Success ()) after)
    (next : after.regs.get? .nextPC = some target) :
    Equal.RISCV64.fetchedStep.run s = .ok true (put after .PC target) := by
  unfold Equal.RISCV64.fetchedStep
  rw [run_bind, fetched mapping s pc i live]
  exact retire_decoded _ 4 _ pc target live.atPC exec next

private theorem readWord {mapping : LinuxMapping} {s : RAMMachine} {p : Address}
    (src : regidx) (pointer : (rX_bits src).run s = .ok p s)
    (grant : Equal.RISCV64.ReadGrant mapping s p 8) (aligned : p.toNat % 8 = 0) :
    (vmem_read src 0 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping p 8)) s := by
  obtain ⟨status, atStatus, mprv⟩ := grant.mstatus
  obtain ⟨mode, atMode⟩ := grant.translationMode
  simpa using registerWordRead (mapping := mapping) (off := (0 : Address)) src pointer
    (by simpa using grant.unmasked) status mode atStatus mprv grant.user atMode
    (by simpa using grant.granted) (by simpa using aligned)

theorem loaded : LoadExpected := by
  intro mapping s pc i p src dst ty position live pointer grant aligned
  have read := readWord src pointer grant aligned
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run (stage s pc) = .ok () (stage s pc) := rfl
  have signed : extend_value false (mappedBytes mapping p 8) = mappedBytes mapping p 8 := by
    simp [extend_value, sign_extend, Sail.BitVec.signExtend]
  rcases position with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
    first
    | apply retire live (target := pc + 4#64) (after := put (stage s pc) .x5 (mappedBytes mapping p 8))
    | apply retire live (target := pc + 4#64) (after := put (stage s pc) .x6 (mappedBytes mapping p 8))
    case next =>
      apply Eq.trans (read_put_other _ _ _ _ _)
      · exact read_put _ _ _
      · decide
    case exec =>
      first
      | change (execute_LOAD 0 (reg 11) (reg 5) false 8).run (stage s pc) = _
      | change (execute_LOAD 0 (reg 12) (reg 6) false 8).run (stage s pc) = _
      simp only [execute_LOAD, run_bind]
      erw [width]
      dsimp only []
      erw [read]
      dsimp only []
      rw [signed]
      rfl

theorem moved : MoveExpected := by
  intro mapping s pc i value src dst ty position live source
  rcases position with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
    first
    | apply retire live (target := pc + 4#64) (after := put (stage s pc) .x5 (value + Site.addend .saveN))
    | apply retire live (target := pc + 4#64) (after := put (stage s pc) .x11 (value + Site.addend .moveQ))
    | apply retire live (target := pc + 4#64) (after := put (stage s pc) .x12 (value + Site.addend .moveN))
    | apply retire live (target := pc + 4#64) (after := put (stage s pc) .x6 (value + Site.addend .limit))
    | apply retire live (target := pc + 4#64) (after := put (stage s pc) .x10 (value + Site.addend .status))
    case next =>
      apply Eq.trans (read_put_other _ _ _ _ _)
      · exact read_put _ _ _
      · decide
    case exec =>
      simp only [Site.instr, Equal.RISCV64.scalar, execute_ITYPE, run_bind, run_pure]
      erw [source]
      rfl

private theorem twiceNext (s : RAMMachine) (one two : Address) :
    put (put s .nextPC one) .nextPC two = put s .nextPC two := by
  simp [put]
  apply Std.ExtDHashMap.ext_get?
  intro r
  by_cases h : Register.nextPC = r <;> simp [h, Std.ExtDHashMap.get?_insert]

theorem branched : BranchExpected := by
  intro mapping s pc n m live hn hm aligned
  have nreg : (stage s pc).regs.get? .x5 = some n :=
    (read_put_other _ _ _ _ (by decide)).trans hn
  have mreg : (stage s pc).regs.get? .x6 = some m :=
    (read_put_other _ _ _ _ (by decide)).trans hm
  have atPC : (stage s pc).regs.get? .PC = some pc :=
    (read_put_other _ _ _ _ (by decide)).trans live.atPC
  have nread : (rX_bits (reg 5#5)).run (stage s pc) = .ok n (stage s pc) := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ nreg]
  have mread : (rX_bits (reg 6#5)).run (stage s pc) = .ok m (stage s pc) := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ mreg]
  have permit := permit_jump (stage s pc) (pc + 28#64) aligned (zca_after_nextPC s _ live.misa)
  by_cases same : n = m
  · rw [if_pos same]
    apply retire live (after := stage s pc)
    · simp [Site.instr, Equal.RISCV64.scalar, execute_BTYPE, run_bind, nread, mread, same, run_pure]
      rfl
    · exact read_put _ _ _
  · rw [if_neg same]
    apply retire live (after := put s .nextPC (pc + 28#64))
    · change (execute_BTYPE 28 (reg 6) (reg 5) .BNE).run (stage s pc) = _
      have sign : sign_extend (m := 64) (28 : BitVec 13) = 28#64 := rfl
      simp only [execute_BTYPE, run_bind, run_pure]
      erw [nread]
      dsimp only []
      erw [mread]
      dsimp only []
      have test : (n != m) = true := by simp [same]
      simp only [test, ↓reduceIte, run_bind]
      erw [run_read _ _ _ atPC, sign]
      dsimp only []
      erw [permit]
      simp only [stage, twiceNext]
    · exact read_put _ _ _

theorem bounded : GuardExpected := by
  intro mapping s pc n live hn hm aligned
  let staged := stage s pc
  have nreg : staged.regs.get? .x5 = some n :=
    (read_put_other _ _ _ _ (by decide)).trans hn
  have mreg : staged.regs.get? .x6 = some (20#64) :=
    (read_put_other _ _ _ _ (by decide)).trans hm
  have atPC : staged.regs.get? .PC = some pc :=
    (read_put_other _ _ _ _ (by decide)).trans live.atPC
  have nread : (rX_bits (reg 5)).run staged = .ok n staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ nreg]
  have mread : (rX_bits (reg 6)).run staged = .ok (20#64) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ mreg]
  have permit := permit_jump staged (pc + 20#64) aligned (zca_after_nextPC s _ live.misa)
  have signed : sign_extend (m := 64) (20 : BitVec 13) = 20#64 := rfl
  have exec :
      (execute_BTYPE 20 (reg 5) (reg 6) .BLTU).run staged =
        .ok (.Retire_Success ()) (if 20 < n.toNat then put staged .nextPC (pc + 20#64) else staged) := by
    simp only [execute_BTYPE, run_bind, nread, mread, run_pure, run_read _ _ _ atPC, signed, permit]
    have cast : (20 : Int) < (n.toNat : Int) ↔ 20 < n.toNat := by omega
    by_cases h : 20 < n.toNat <;>
      simp [zopz0zI_u, Sail.BitVec.toNatInt, cast, h, run_pure, run_bind, run_read _ _ _ atPC, permit, RETIRE_SUCCESS]
  by_cases h : 20 < n.toNat
  · rw [if_pos h]
    apply retire live (after := put s .nextPC (pc + 20#64))
    · simpa only [Site.instr, Equal.RISCV64.scalar, if_pos h, staged, stage, twiceNext] using exec
    · exact read_put _ _ _
  · rw [if_neg h]
    apply retire live (after := staged)
    · simpa only [Site.instr, Equal.RISCV64.scalar, if_neg h] using exec
    · exact read_put _ _ _

theorem jumped : JumpExpected := by
  intro mapping s pc live even
  have sign : sign_extend (m := 64) (-18960 : BitVec 21) = -18960#64 := by decide +kernel
  have target : pc + (-18960#64) = pc - 18960#64 := by bv_omega
  let staged := stage s pc
  have atPC : staged.regs.get? .PC = some pc :=
    (read_put_other _ _ _ _ (by decide)).trans live.atPC
  have atNext : staged.regs.get? .nextPC = some (pc + 4#64) := read_put _ _ _
  have permit := permit_jump staged (pc - 18960#64) even (zca_after_nextPC s _ live.misa)
  have zeroWrite (t : RAMMachine) : (wX_bits (reg 0) (pc + 4#64)).run t = .ok () t := rfl
  apply retire live (after := put s .nextPC (pc - 18960#64))
  · have getNext : (get_next_pc ()).run staged = .ok (pc + 4#64) staged := run_read _ _ _ atNext
    change (execute_JAL (-18960) (reg 0)).run staged = _
    simp only [execute_JAL, run_bind, run_pure, getNext, run_read _ _ _ atPC, sign, target, permit, zeroWrite]
    simp only [staged, stage, twiceNext]
  · exact read_put _ _ _

theorem returned : ReturnExpected := by
  intro mapping s pc target live link even
  let staged := stage s pc
  have atLink : staged.regs.get? .x1 = some target :=
    (read_put_other _ _ _ _ (by decide)).trans link
  have pads := landing_pads_after_nextPC s (pc + 4#64) live.misa live.supervisor live.machine live.user
  apply retire live (after := put s .nextPC target)
  · have exec := run_link_return staged target (pc + 4#64) atLink (read_put _ _ _) even
      (zca_after_nextPC s _ live.misa) pads
    simpa only [Site.instr, Equal.RISCV64.scalar, staged, stage, twiceNext] using exec
  · exact read_put _ _ _

theorem stored : StoreExpected := by
  intro mapping s pc target physical live pointer aligned grant
  let staged := stage s pc
  have ptr : staged.regs.get? .x13 = some target :=
    (read_put_other _ _ _ _ (by decide)).trans pointer
  have readPtr : (rX_bits (reg 13)).run staged = .ok target staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ ptr]
  have unm : (transform_effective_address (.Virtaddr target) (.Store .Data)).run staged =
      .ok (.Virtaddr target) staged := grant.unmasked
  have writes : (vmem_write_addr (.Virtaddr target) 8 0 (.Store .Data) false false false).run staged =
      .ok (.Ok true) (patchWord staged physical 0) := virtualWordWrite grant aligned 0
  have access : (vmem_write (reg 13) 0 8 0 (.Store .Data) false false false).run staged =
      .ok (.Ok true) (patchWord staged physical 0) := by
    change (rX_bits (.Regidx 13#5)).run staged = .ok target staged at readPtr
    simp only [EStateM.run] at readPtr unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, readPtr, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
    erw [writes]
    rfl
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run staged = .ok () staged := rfl
  have zero : (rX_bits (reg 0)).run staged = .ok 0 staged := rfl
  apply retire live (after := patchWord staged physical 0)
  · change (execute_STORE 0 (reg 0) (reg 13) 8).run staged = _
    simp only [execute_STORE, run_bind, run_pure, width, zero]
    erw [access]
    rfl
  · rw [Equal.RISCV64.patchedWordRegs]
    exact read_put _ _ _

end Quic.CidIs.RISCV64
