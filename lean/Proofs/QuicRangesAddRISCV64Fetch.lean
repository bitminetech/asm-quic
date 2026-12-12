import Expected.QuicRangesAddRISCV64

noncomputable section

namespace Quic.RangesAdd.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)
open Quic.CrxTouches.Registered (Obs)

theorem transition_deterministic {load : Load .linuxRV} {s t u : RAMMachine} {left right : Obs}
    (first : transition load s left t) (second : transition load s right u) :
    left = right ∧ t = u := by
  obtain ⟨off, _, width, ins, _, pc, fetch₁, observed₁, executed₁⟩ := first
  obtain ⟨off', _, width', ins', _, pc', fetch₂, observed₂, executed₂⟩ := second
  have samePC : atOffset load.actualEntry off = atOffset load.actualEntry off' :=
    Option.some.inj (pc.symm.trans pc')
  rw [← samePC] at observed₂
  have sameInstr := fetch₁.symm.trans fetch₂
  injection sameInstr with sameOption
  have both := Option.some.inj sameOption
  have sameWidth : width = width' := congrArg Prod.fst both
  have sameDecoded : ins = ins' := congrArg Prod.snd both
  subst width'
  subst ins'
  constructor
  · have result := observed₁.symm.trans observed₂
    injection result
  · have result := executed₁.symm.trans executed₂
    injection result

theorem image_bound : offsets.all (fun off => off + 4 ≤ image.length) = true := by
  decide +kernel

end Quic.RangesAdd.RISCV64
