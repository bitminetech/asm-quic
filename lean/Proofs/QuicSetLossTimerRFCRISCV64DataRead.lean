import Proofs.QuicSetLossTimerRFCRISCV64Passive
import Expected.QuicSetLossTimerRFCRISCV64DataRead
import Proofs.QuicCloseTimerRISCV64SuffixSteps

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)
open Quic.CloseTimer.RISCV64 (decodeRegister pauseEnabled executeLoad)

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private theorem loadIndex (i : Fin 13) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by
  have bound := i.isLt
  simp only [Fin.ext_iff]
  omega

private def ld (spec : LoadSite) : instruction :=
  if spec.width = 2 then .C_LDSP (BitVec.ofNat 6 (spec.displacement / 8), .Regidx spec.destination)
  else .LOAD (BitVec.ofNat 12 spec.displacement, .Regidx spec.source, .Regidx spec.destination, false, 8)

theorem data_read_equal : DataReadExpected := by
  intro mapping base pointer s i status mode spec pc next stage address atPC atPtr aligned
    feature noLanding grant unmasked atStatus mprv user translated ram alignment
  let value := mappedBytes mapping address 8
  let after := loadedValue spec stage value
  let t := put after .PC next
  have pointerRead : (rX_bits (.Regidx spec.source)).run stage = .ok pointer stage := by
    rcases loadIndex i with a | a | a | a | a | a | a | a | a | a | a | a | a <;> subst i
    · simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
        run_read stage .x2 pointer
          ((read_put_other _ _ _ _ (by decide : Register.x2 ≠ .nextPC)).trans atPtr)
    · simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
        run_read stage .x10 pointer
          ((read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)).trans atPtr)
    · simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
        run_read stage .x9 pointer
          ((read_put_other _ _ _ _ (by decide : Register.x9 ≠ .nextPC)).trans atPtr)
    · simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
        run_read stage .x2 pointer
          ((read_put_other _ _ _ _ (by decide : Register.x2 ≠ .nextPC)).trans atPtr)
    · simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
        run_read stage .x20 pointer
          ((read_put_other _ _ _ _ (by decide : Register.x20 ≠ .nextPC)).trans atPtr)
    · simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
        run_read stage .x9 pointer
          ((read_put_other _ _ _ _ (by decide : Register.x9 ≠ .nextPC)).trans atPtr)
    · simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
        run_read stage .x2 pointer
          ((read_put_other _ _ _ _ (by decide : Register.x2 ≠ .nextPC)).trans atPtr)
    · simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
        run_read stage .x20 pointer
          ((read_put_other _ _ _ _ (by decide : Register.x20 ≠ .nextPC)).trans atPtr)
    · simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
        run_read stage .x9 pointer
          ((read_put_other _ _ _ _ (by decide : Register.x9 ≠ .nextPC)).trans atPtr)
    · simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
        run_read stage .x9 pointer
          ((read_put_other _ _ _ _ (by decide : Register.x9 ≠ .nextPC)).trans atPtr)
    · simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
        run_read stage .x2 pointer
          ((read_put_other _ _ _ _ (by decide : Register.x2 ≠ .nextPC)).trans atPtr)
    · simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
        run_read stage .x2 pointer
          ((read_put_other _ _ _ _ (by decide : Register.x2 ≠ .nextPC)).trans atPtr)
    · simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using
        run_read stage .x5 pointer
          ((read_put_other _ _ _ _ (by decide : Register.x5 ≠ .nextPC)).trans atPtr)
  have data := registerWordRead (.Regidx spec.source) pointerRead unmasked status mode
    atStatus mprv user translated ram alignment
  have immediate : sign_extend (m := 64) (BitVec.ofNat 12 spec.displacement) =
      BitVec.ofNat 64 spec.displacement := by
    rcases loadIndex i with a | a | a | a | a | a | a | a | a | a | a | a | a <;> subst i <;> decide
  have effect : (execute (ld spec)).run stage = .ok (.Retire_Success ()) after := by
    have expanded : execute (ld spec) =
        execute_LOAD (BitVec.ofNat 12 spec.displacement) (.Regidx spec.source)
          (.Regidx spec.destination) false 8 := by
      unfold spec
      rcases loadIndex i with a | a | a | a | a | a | a | a | a | a | a | a | a <;> subst i <;> rfl
    rw [expanded]
    refine executeLoad stage after _ _ _ value ?_ ?_
    · rw [immediate]
      exact data
    · rcases loadIndex i with a | a | a | a | a | a | a | a | a | a | a | a | a <;> subst i <;> rfl
  have atNext : after.regs.get? .nextPC = some next := by
    unfold after loadedValue
    split
    · exact (read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x10)).trans (read_put _ _ _)
    · exact (read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x5)).trans (read_put _ _ _)
  have fetched := fetch_from_mapping pc (halfword spec.site) (halfword (spec.site + 2))
    atPC aligned feature (initialFetchGranules_to_fetchGranules grant)
  have obs : observe base s = some (pc, some (address, 8), none) := by
    unfold observe
    rw [atPC]
    have delta : (pc - base).toNat = spec.site := Quic.CloseTimer.RISCV64.delta base spec.site (by
      rcases loadIndex i with a | a | a | a | a | a | a | a | a | a | a | a | a <;> subst i <;> decide)
    simp only [bind, Option.bind, delta]
    unfold spec address
    rcases loadIndex i with a | a | a | a | a | a | a | a | a | a | a | a | a <;> subst i
    all_goals
      first
      | change s.regs.get? .x2 = some pointer at atPtr
      | change s.regs.get? .x5 = some pointer at atPtr
      | change s.regs.get? .x9 = some pointer at atPtr
      | change s.regs.get? .x10 = some pointer at atPtr
      | change s.regs.get? .x20 = some pointer at atPtr
      simp [loadSite, atPtr] <;> rfl
  have retired : (retireFetched execute).run s = .ok true t := by
    by_cases compressed : spec.width = 2
    · have kind : isRVC (halfword spec.site) = true := by
        unfold spec at compressed ⊢
        rcases loadIndex i with a | a | a | a | a | a | a | a | a | a | a | a | a <;> subst i <;>
          first | decide | contradiction
      rw [if_pos kind] at fetched
      have decoded : (encdec_compressed_backwards (halfword spec.site)).run s = .ok (ld spec) s := by
        unfold spec at compressed ⊢
        rcases loadIndex i with a | a | a | a | a | a | a | a | a | a | a | a | a <;> subst i
        all_goals try contradiction
        all_goals
          unfold encdec_compressed_backwards
          simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister,
            feature, ↓reduceIte]
          rfl
      have step := retire_compressed (after := after) execute _ _ pc next atPC fetched decoded
      have jump : pc + 2#64 = next := by unfold next; rw [compressed]
      rw [jump] at step
      exact step effect atNext
    · have width : spec.width = 4 := by
        rcases loadIndex i with a | a | a | a | a | a | a | a | a | a | a | a | a <;> subst i <;>
          first | decide | contradiction
      have kind : isRVC (halfword spec.site) ≠ true := by
        rcases loadIndex i with a | a | a | a | a | a | a | a | a | a | a | a | a <;> subst i <;>
          first | decide | contradiction
      rw [if_neg kind] at fetched
      have decoded : (encdec_backwards (halfword (spec.site + 2) ++ halfword spec.site)).run s =
          .ok (ld spec) s := by
        unfold spec at width ⊢
        rcases loadIndex i with a | a | a | a | a | a | a | a | a | a | a | a | a <;> subst i
        all_goals try contradiction
        all_goals
          unfold encdec_backwards
          simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister,
            pauseEnabled, noLanding, ↓reduceIte]
          rfl
      have step := retire_base (after := after) execute _ _ pc next atPC fetched decoded
      have jump : pc + 4#64 = next := by unfold next; rw [width]
      rw [jump] at step
      exact step effect atNext
  exact ⟨t, .next obs retired (by apply Unchanged.putReg (by decide); unfold after loadedValue; split <;> keepRegisters) (.done _), rfl⟩

end Quic.SetLossTimer.RFC9002.RISCV64
