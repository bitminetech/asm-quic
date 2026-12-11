import Expected.QuicCopyRISCV64RAM
import Proofs.QuicCopyRISCV64Word
import Proofs.RISCV64WordRAM

noncomputable section
set_option maxHeartbeats 1000000
namespace Quic.Copy.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

private theorem noPads {mapping : LinuxMapping} {s : RAMMachine} {pc : Address} {offset : Nat}
    (live : Live mapping s pc offset) : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s :=
  landing_pads_disabled s live.user (user_landing_disabled s live.misa live.supervisor live.machine)

private theorem readWord {mapping : LinuxMapping} {staged : RAMMachine} {address : Address}
    (r : regidx) (pointer : (rX_bits r).run staged = .ok address staged)
    (grant : ReadGrant mapping staged address 8) (aligned : address.toNat % 8 = 0) :
    (vmem_read r 0 8 (.Load .Data) false false false).run staged =
      .ok (.Ok (mappedBytes mapping address 8)) staged := by
  obtain ⟨status, atStatus, mprv⟩ := grant.mstatus
  obtain ⟨mode, atMode⟩ := grant.translationMode
  have eq : address + (0 : Address) = address := BitVec.add_zero _
  have h := registerWordRead (mapping := mapping) (off := (0 : Address)) r pointer
    (by rw [eq]; exact grant.unmasked) status mode atStatus mprv grant.user atMode
    (by rw [eq]; exact grant.granted) (by rw [eq]; exact aligned)
  rw [eq] at h
  exact h

theorem mappedRead : MappedReadExpected := by
  constructor
  · intro mapping s pc address offset reg isGPR choice live value alignment next staged grant word dst
    rcases choice with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have pointer : staged.regs.get? .x12 = some address :=
        (read_put_other _ _ _ _ (by decide)).trans value
      have rx : (rX_bits (.Regidx 12)).run staged = .ok address staged := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x12 address pointer]
      exact loadWord mapping s pc 0 _ _ word dst (.inl ⟨rfl, rfl, rfl⟩) live.atPC live.aligned
        (zca_enabled s live.misa) (noPads live) live.image (readWord _ rx grant alignment) rfl
        ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
    · have pointer : staged.regs.get? .x11 = some address :=
        (read_put_other _ _ _ _ (by decide)).trans value
      have rx : (rX_bits (.Regidx 11)).run staged = .ok address staged := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x11 address pointer]
      exact loadWord mapping s pc 16 _ _ word dst (.inr ⟨rfl, rfl, rfl⟩) live.atPC live.aligned
        (zca_enabled s live.misa) (noPads live) live.image (readWord _ rx grant alignment) rfl
        ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  · intro mapping s pc address live value next staged grant
    have pointer : staged.regs.get? .x11 = some address :=
      (read_put_other _ _ _ _ (by decide)).trans value
    have rx : (rX_bits (.Regidx 11)).run staged = .ok address staged := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x11 address pointer]
    obtain ⟨status, atStatus, mprv⟩ := grant.mstatus
    obtain ⟨mode, atMode⟩ := grant.translationMode
    have eq : address + (0 : Address) = address := BitVec.add_zero _
    have read := registerWidth1Read (mapping := mapping) (.Regidx 11) (off := (0 : Address)) rx
      (by rw [eq]; exact grant.unmasked) status mode atStatus mprv grant.user atMode
      (by rw [eq]; exact grant.granted) (by omega)
    rw [eq] at read
    exact loadByte mapping s pc _ _ live.atPC live.aligned (zca_enabled s live.misa) (noPads live)
      live.image (by simpa only [BitVec.add_zero] using read) rfl
      ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))

private theorem patchedWordRegs (s : RAMMachine) (physical word : Address) :
    (patchWord s physical word).regs = s.regs := by
  unfold patchWord
  generalize List.range 8 = indices
  induction indices generalizing s with
  | nil => rfl
  | cons i tail ih => exact ih _

theorem mappedWrite : MappedWriteExpected := by
  constructor
  · intro mapping s pc address physical word live pointer data alignment next staged grant
    have a : staged.regs.get? .x10 = some address :=
      (read_put_other _ _ _ _ (by decide)).trans pointer
    have w : staged.regs.get? .x15 = some word :=
      (read_put_other _ _ _ _ (by decide)).trans data
    have atAddr : (rX_bits (.Regidx 10)).run staged = .ok address staged := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x10 address a]
    have atData : (rX_bits (.Regidx 15)).run staged = .ok word staged := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x15 word w]
    have unmasked := grant.unmasked
    have writable := virtualWordWrite grant alignment word
    have write : (vmem_write (.Regidx 10) 0 8 word (.Store .Data) false false false).run staged =
        .ok (.Ok true) (patchWord staged physical word) := by
      change (rX_bits (.Regidx 10#5)).run staged = .ok address staged at atAddr
      simp only [EStateM.run] at atAddr unmasked writable
      simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, atAddr, unmasked, writable,
        SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
        ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
        Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
    apply storeWord mapping s pc word _ live.atPC live.aligned (zca_enabled s live.misa) (noPads live)
      live.image atData write
    rw [patchedWordRegs]
    exact read_put _ _ _
  · intro mapping s pc address physical word live pointer data next staged grant
    have a : staged.regs.get? .x10 = some address :=
      (read_put_other _ _ _ _ (by decide)).trans pointer
    have w : staged.regs.get? .x15 = some word :=
      (read_put_other _ _ _ _ (by decide)).trans data
    have atAddr : (rX_bits (.Regidx 10)).run staged = .ok address staged := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x10 address a]
    have atData : (rX_bits (.Regidx 15)).run staged = .ok word staged := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x15 word w]
    have eq : address + (0 : Address) = address := BitVec.add_zero _
    have write := registerByteWrite (.Regidx 10) (off := (0 : Address)) (physical := physical) atAddr
      (by rw [eq]; exact grant) (word.truncate 8)
    exact storeByte mapping s pc word _ live.atPC live.aligned (zca_enabled s live.misa) (noPads live)
      live.image atData write (read_put _ _ _)

end Quic.Copy.RISCV64
