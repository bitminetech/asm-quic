import Proofs.QuicCrxCompactRISCV64Public

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000


theorem scanPublic (rel : PublicInput l l' s s') (small : (countWord l s).toNat ≤ 4)
    (i n : Nat) (active : i+n < (countWord l s).toNat) :
    scanTrace l s i n = scanTrace l' s' i n := by
  induction n generalizing i with
  | zero => simp only [scanTrace,counterTrace,rel.pc]
  | succ n ih =>
    have prev := rel.words small i (by omega)
    have next := rel.words small (i+1) (by omega)
    simp only [scanTrace,tooClose,next.1,next.2,prev.2,counterTrace,nextReads,nextHighReads,
      slot,rel.keys,rel.pc,ih (i+1) (by omega)]

theorem validationPublic (rel : PublicInput l l' s s') (small : (countWord l s).toNat ≤ 4)
    (pos : 0 < (countWord l s).toNat) : validationTrace l s = validationTrace l' s' := by
  have first := rel.words small 0 pos
  have scan := scanPublic rel small 0 ((countWord l s).toNat - 1) (by omega)
  simp only [validationTrace,startTrace,headTrace,firstReads,firstChecks,slot,rel.keys,rel.pc,
    first.1,first.2,rel.taken,← rel.count,scan]

theorem rollbackPublic (rel : PublicInput l l' s s') (small : (countWord l s).toNat ≤ 4)
    (pos : 0 < (countWord l s).toNat) : unchangedTrace l s = unchangedTrace l' s' := by
  rw [unchangedTrace,unchangedTrace,publicEnd rel small pos,validationPublic rel small pos]
  cases checkedEnd l' s' <;> simp only [guardTail,exitTrace,decision,rel.origin,rel.taken,rel.pc]

theorem rewritePublic (entry : Entered machine l s) (other : Entered machine l' s')
    (rel : PublicInput l l' s s') (ctx : Changes l s last) (size : (countWord l s).toNat = n+1) :
    rewriteTrace l.actualEntry (key l s).space (takenWord l s) n (copiedBlock l s) =
    rewriteTrace l'.actualEntry (key l' s').space (takenWord l' s') n (copiedBlock l' s') := by
  have ctx' : Changes l' s' last := ⟨by rw [← rel.count];exact ctx.small,
    by rw [← rel.count];exact ctx.pos,
    (publicEnd rel ctx.small ctx.pos).symm.trans ctx.hit,(publicMove rel ctx.small).mp ctx.update⟩
  have r1 := (outputExpected entry ctx n size).1
  have r2 := (outputExpected other ctx' n (rel.count ▸ size)).1
  have first := rel.ranges 0 (by decide) ctx.pos
  have take := (publicDecode rel ctx.small).2.1
  unfold rewriteTrace
  rw [first,take] at r1
  by_cases drop : (inputState l' s').taken =
      (rangeAt (liveByte s' s'.machine) (key l' s').space 0).stop
  · rw [if_pos (r1.mpr drop),if_pos (r2.mpr drop),rel.keys,rel.pc]
  · rw [if_neg (mt r1.mp drop),if_neg (mt r2.mp drop),rel.keys,rel.pc]

theorem canonicalTracePublic (entry : Entered machine l s) (other : Entered machine l' s')
    (agree : agreement machine l l' s s') : completeTrace l s = completeTrace l' s' := by
  have rel := publicInput agree
  unfold completeTrace
  rw [← rel.count]
  split
  · simp only [countTrace,rel.pc,rel.keys]
  next ok =>
    have small := Nat.le_of_not_gt ok
    split
    · simp only [emptyTrace,startTrace,exitTrace,emptyRoute,rel.pc,rel.keys,rel.origin,rel.taken]
    next nz =>
      have pos := Nat.pos_of_ne_zero nz
      by_cases go : willMove l s
      · rw [if_pos go,if_pos ((publicMove rel small).mp go)]
        have last : ∃ last, checkedEnd l s = some last := by
          have good := go.1
          unfold Quic.Reference.CrxCompact.status at good
          split at good
          · contradiction
          next h =>
            have valid : Quic.Reference.CrxCompact.valid (inputState l s) = true := by simpa using h
            exact Option.isSome_iff_exists.mp ((validScan small pos).mp valid).1
        obtain ⟨last,hit⟩ := last
        have ctx : Changes l s last := ⟨small,pos,hit,go⟩
        have decoded := publicDecode rel small
        have size : (countWord l s).toNat = (countWord l s).toNat-1+1 := by omega
        rw [updatedTrace,updatedTrace,rewritePublic entry other rel ctx size,
          validationPublic rel small pos,publicEnd rel small pos]
        simp only [decision,transferTrace,publishTrace,bodyLength,decoded.2.2,decoded.2.1,
          exitTrace,rel.pc,rel.keys,rel.origin,rel.taken]
      · rw [if_neg go,if_neg (mt (publicMove rel small).mpr go)]
        exact rollbackPublic rel small pos

end Quic.CrxCompact.RISCV64
