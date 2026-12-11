import Expected.QuicSlotRVFetch
import Proofs.QuicSlotRV
import Proofs.RISCV64StableRAM

noncomputable section
namespace Quic.Slot.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem fetchBits (i : Fin decodedSites.length) :
    let off := (siteAt i).1
    (match (siteAt i).2.1 with
      | .short half => isRVC (imageHalf off) = true ∧ imageHalf off = half
      | .long word => isRVC (imageHalf off) = false ∧ (BitVec.append (imageHalf (off + 2)) (imageHalf off)) = word) := by
  obtain ⟨k, hk⟩ := i
  change k < 19 at hk
  have sites : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
      k = 16 ∨ k = 17 ∨ k = 18 := by omega
  rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [siteAt, decodedSites, List.getElem_cons_succ, List.getElem_cons_zero] <;> decide +kernel

private theorem enabledMultiply (s : RAMMachine) (misa : s.regs.get? .misa = some 0x800000000014112d#64) :
    (currentlyEnabled .Ext_M).run s = .ok true s ∧
      (currentlyEnabled .Ext_Zmmul).run s = .ok true s := by
  have mul : (currentlyEnabled .Ext_M).run s = .ok true s := by
    simp only [currentlyEnabled, run_bind, run_pure, run_read s .misa _ misa]
    rw [show (hartSupports .Ext_M && _get_Misa_M 0x800000000014112d#64 == 1#1) = true by decide +kernel]
  refine ⟨mul, ?_⟩
  simp only [currentlyEnabled, run_bind, run_pure, run_read s .misa _ misa]
  rw [show (hartSupports .Ext_Zmmul ||
    (hartSupports .Ext_M && _get_Misa_M 0x800000000014112d#64 == 1#1)) = true by decide +kernel]

theorem fetched_at : FetchedAtExpected := by
  intro mapping initial base footprint scope ctx s i frame pc
  obtain ⟨aligned, word, low, upper, image⟩ := ctx.atSites i
  have fetched := fetch_from_initial_frame ctx.platform frame _ _ _ word low upper image ctx.misa pc aligned
  have bits := fetchBits i
  constructor
  · cases shape : (siteAt i).2.1 with
    | short half =>
        simp only [shape] at bits ⊢
        rw [bits.1, if_pos rfl, bits.2] at fetched
        exact fetched
    | long word =>
        simp only [shape] at bits ⊢
        rw [bits.1, if_neg (by decide : false ≠ true)] at fetched
        have h : (imageHalf ((siteAt i).1 + 2) ++ imageHalf (siteAt i).1 : BitVec 32) = word := bits.2
        rw [h] at fetched
        exact fetched
  · have zca := zca_of_frame frame ctx.misa
    have landing := landing_disabled_of_frame frame ctx.misa ctx.supervisor ctx.machine ctx.privilege
    have machine : s.regs.get? .misa = some 0x800000000014112d#64 :=
      (frame.1 .misa (by simp [ScratchRegister])).symm.trans ctx.misa
    have ⟨mul, zmmul⟩ := enabledMultiply s machine
    have all := code_decodes.2.2 s zca landing mul zmmul
    have atSite := congrArg (fun list : List _ => list[i.val]?) all
    simp only [List.getElem?_map, List.getElem?_eq_getElem i.isLt, Option.map_some] at atSite
    exact Option.some.inj atSite

theorem execute_dispatch : DispatchExpected := by
  intro i s
  obtain ⟨k, hk⟩ := i
  change k < 19 at hk
  have sites : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
      k = 16 ∨ k = 17 ∨ k = 18 := by omega
  rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem retire_at : RetireExpected := by
  intro mapping initial base footprint scope ctx s i after next frame pc effect atNext
  obtain ⟨fetched, decoded⟩ := fetched_at mapping initial base footprint scope ctx s i frame pc
  cases shape : (siteAt i).2.1 with
  | short half =>
      simp only [shape, decodeEncoding, Encoding.width] at fetched decoded effect
      exact retire_compressed executeSite half _ _ _ pc fetched decoded effect atNext
  | long word =>
      simp only [shape, decodeEncoding, Encoding.width] at fetched decoded effect
      exact retire_base executeSite word _ _ _ pc fetched decoded effect atNext

end Quic.Slot.RISCV64
