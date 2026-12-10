import Requirements.QuicVputRISCV64
import Proofs.QuicVputRISCV64Decode
import Proofs.RISCV64StableRAM

noncomputable section
namespace Quic.Vput.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

theorem fetch_at (c : EntryContext) (entry : Entry c) (s : RAMMachine)
    (frame : ProtectedFrame c.footprint c.initial s)
    (offset : Nat) (site : offset ∈ sites)
    (pc : s.regs.get? .PC = some (c.base + BitVec.ofNat 64 offset)) :
    let half := halfword offset
    let high := if offset = 80 then c.upper else halfword (offset + 2)
    (fetch ()).run s = .ok (if isRVC half then .F_RVC half else .F_Base (high ++ half)) s := by
  have even : offset % 2 = 0 := by
    have all : ∀ i ∈ sites, i % 2 = 0 := by decide +kernel
    exact all offset site
  have aligned : Sail.BitVec.access (c.base + BitVec.ofNat 64 offset) 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod, entry.baseAligned,
      Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), even]
  exact fetch_from_initial_frame entry.platform frame _ _ _ (entry.codeScope _ _)
    (entry.codeScope _ _) (entry.codeScope _ _) (entry.fetchAt offset site) entry.misa pc aligned

theorem retiredPrefix (n : Nat) (s t : RAMMachine) (trace : List Observation)
    (h : ((do
      match ← fetch () with
      | .F_RVC word => step 2 (← encdec_compressed_backwards word)
      | .F_Base word => step 4 (← encdec_backwards word)
      | _ => pure none) : SailM (Option (List Observation))).run s = .ok (some trace) t) :
    (run (n + 1)).run s = ((run n >>= fun rest => pure (rest.map (trace ++ ·))) :
      SailM (Option (List Observation))).run t := by
  rw [run, run_bind]
  simp only [run_bind] at h
  cases fetched : (fetch ()).run s with
  | error => rw [fetched] at h; contradiction
  | ok f m =>
    simp only [fetched] at h
    cases f <;> simp only [run_bind, run_pure] at h ⊢
    case F_RVC word =>
      cases decoded : (encdec_compressed_backwards word).run m with
      | error => simp [decoded] at h
      | ok inst state =>
        simp only [decoded] at h ⊢
        rw [h]
        change ((run n >>= fun rest => pure (rest.map (trace ++ ·))) :
          SailM (Option (List Observation))).run t = _
        simp only [run_bind, run_pure]
    case F_Base word =>
      cases decoded : (encdec_backwards word).run m with
      | error => simp [decoded] at h
      | ok inst state =>
        simp only [decoded] at h ⊢
        rw [h]
        change ((run n >>= fun rest => pure (rest.map (trace ++ ·))) :
          SailM (Option (List Observation))).run t = _
        simp only [run_bind, run_pure]
    all_goals simp_all

theorem runAt (c : EntryContext) (entry : Entry c) (s t : RAMMachine)
    (frame : ProtectedFrame c.footprint c.initial s)
    (i n width : Nat) (site : i ∈ sites)
    (pc : s.regs.get? .PC = some (c.base + BitVec.ofNat 64 i))
    (inst : instruction) (table : expandedAt i = some (width, inst))
    (trace : List Observation) (observed : (observe inst).run s = .ok trace s)
    (retired : (retireDecoded executeSite width inst).run s = .ok true t) :
    (run (n + 1)).run s = ((run n >>= fun rest => pure (rest.map (trace ++ ·))) :
      SailM (Option (List Observation))).run t := by
  apply retiredPrefix
  have fetchResult := fetch_at c entry s frame i site pc
  have decoded := decode_image i site s (zca_of_frame frame entry.misa)
    (landing_disabled_of_frame frame entry.misa entry.supervisor entry.machine entry.privilege)
  rw [table, run_map] at decoded
  have plain : (decodeAt i).run s = .ok (width, inst) s := by
    cases hd : (decodeAt i).run s <;> simp_all
  have same (d : SailM instruction) (bytes' : Nat)
      (go : ((fun next => (bytes', expand next)) <$> d : SailM (Nat × instruction)).run s =
        .ok (width, inst) s) :
      ((d >>= step bytes') : SailM (Option (List Observation))).run s = .ok (some trace) t := by
    rw [run_map] at go
    rw [run_bind]
    cases dec : d.run s with
    | error => simp [dec] at go
    | ok next st =>
      simp only [dec, EStateM.Result.ok.injEq, Prod.mk.injEq] at go
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := go
      simp only [step, run_bind, observed, retired, if_true, run_pure]
  simp only [run_bind, fetchResult]
  by_cases compressed : isRVC (halfword i) = true
  · simp only [compressed, if_true]
    have go : (((fun next => (2, expand next)) <$> encdec_compressed_backwards (halfword i)) :
        SailM (Nat × instruction)).run s = .ok (width, inst) s := by
      simpa only [decodeAt, compressed, if_true, run_map, run_bind, run_pure] using plain
    exact same _ 2 go
  · have last : i ≠ 80 := by
      intro h
      subst i
      exact compressed (by decide)
    simp only [compressed, last, if_false]
    have go : (((fun next => (4, expand next)) <$>
        encdec_backwards (halfword (i + 2) ++ halfword i)) :
        SailM (Nat × instruction)).run s = .ok (width, inst) s := by
      simpa only [decodeAt, compressed, Bool.false_eq_true, if_false, run_map, run_bind, run_pure] using plain
    exact same _ 4 go

#print axioms fetch_at
#print axioms runAt

end Quic.Vput.RISCV64
