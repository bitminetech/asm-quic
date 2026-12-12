import Expected.QuicRangesAddRISCV64
import Proofs.RISCV64LinuxRAM

noncomputable section

namespace Quic.RangesAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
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

def encodedInstruction (off : Nat) : SailM (Option (Nat × instruction)) :=
  if isRVC (halfword off) then
    (fun i => some (2, i)) <$> encdec_compressed_backwards (halfword off)
  else
    (fun i => some (4, i)) <$> encdec_backwards (halfword (off + 2) ++ halfword off)

/-- Resolve the fetched instruction from the linked bytes under the live RAM grant. -/
theorem fetch_encoded {mapping : LinuxMapping} {s : RAMMachine} (pc : Address) (off : Nat)
    (atPC : s.regs.get? .PC = some pc) (aligned : Sail.BitVec.access pc 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (granted : InitialFetchGranules mapping s pc (halfword off) (halfword (off + 2))) :
    fetchDecode.run s = (encodedInstruction off).run s := by
  have fetched := fetch_from_mapping pc (halfword off) (halfword (off + 2))
    atPC aligned compressed ⟨granted.word, granted.low, granted.upper⟩
  unfold fetchDecode encodedInstruction
  rw [run_bind, fetched]
  cases isRVC (halfword off) <;> simp only [ Bool.false_eq_true, if_false, if_true, run_map, run_bind, run_pure]

private theorem decode_register (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private def statusInstruction (value : BitVec 6) : instruction :=
  .C_LI (value, .Regidx 10)

private def returnInstruction : instruction := .C_JR (.Regidx 1)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem encoded_status_returns (s : RAMMachine) (off : Nat)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (site : off = 234 ∨ off = 236 ∨ off = 238 ∨ off = 240 ∨ off = 242 ∨ off = 244) :
    (encodedInstruction off).run s = .ok (some (2,
      if off = 234 then statusInstruction 0 else if off = 238 then statusInstruction 2
      else if off = 242 then statusInstruction 1 else returnInstruction)) s := by
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold encodedInstruction
     rw [if_pos (by decide : isRVC (halfword _) = true)]
     unfold encdec_compressed_backwards
     simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, ↓reduceIte, compressed, decode_register]
     rfl)

/-- Each linked compressed return retires through Sail's JALR semantics. -/
theorem fetched_return (load : Load .linuxRV) (mapping : LinuxMapping) (s : RAMMachine) (off : Nat)
    (site : off = 236 ∨ off = 240 ∨ off = 244)
    (apart : atOffset load.actualEntry off ≠ continuation load)
    (atPC : s.regs.get? .PC = some (atOffset load.actualEntry off))
    (aligned : Sail.BitVec.access (atOffset load.actualEntry off) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (granted : InitialFetchGranules mapping s (atOffset load.actualEntry off)
      (halfword off) (halfword (off + 2)))
    (atLink : s.regs.get? .x1 = some (continuation load))
    (alignedLink : Sail.BitVec.access (continuation load) 0 = 0#1)
    (stageCompressed : (currentlyEnabled .Ext_Zca).run
      (put s .nextPC (atOffset load.actualEntry off + 2)) = .ok true
      (put s .nextPC (atOffset load.actualEntry off + 2)))
    (stageNoLandingPad : (currentlyEnabled .Ext_Zicfilp).run
      (put s .nextPC (atOffset load.actualEntry off + 2)) = .ok false
      (put s .nextPC (atOffset load.actualEntry off + 2))) :
    ∃ t obs, transition load s obs t ∧ obs.data = [] ∧
      t.regs.get? .PC = some (continuation load) ∧
      t.regs.get? .x10 = s.regs.get? .x10 := by
  let pc := atOffset load.actualEntry off
  let stage := put s .nextPC (pc + 2#64)
  let jumped := put stage .nextPC (continuation load)
  let final := put jumped .PC (continuation load)
  let obs : Obs := ⟨⟨.fetch, pc, if pc.toNat % 4 = 0 then 4 else 2⟩, [], []⟩
  have member : off ∈ offsets := by
    rcases site with rfl | rfl | rfl <;> decide +kernel
  have short : isRVC (halfword off) = true := by
    rcases site with rfl | rfl | rfl <;> decide +kernel
  have fetched := fetch_from_mapping pc (halfword off) (halfword (off + 2))
    atPC aligned compressed ⟨granted.word, granted.low, granted.upper⟩
  have rawFetch : (fetch ()).run s = .ok (.F_RVC (halfword off)) s := by
    rwa [short, if_pos rfl] at fetched
  have decoded := encoded_status_returns s off compressed (by
    rcases site with rfl | rfl | rfl <;> decide)
  have returnSite : (if off = 234 then statusInstruction 0 else if off = 238 then statusInstruction 2
      else if off = 242 then statusInstruction 1 else returnInstruction) = returnInstruction := by
    rcases site with rfl | rfl | rfl <;> rfl
  rw [returnSite] at decoded
  have rawDecoded : (encdec_compressed_backwards (halfword off)).run s = .ok returnInstruction s := by
    unfold encodedInstruction at decoded
    rw [if_pos short, run_map] at decoded
    cases h : (encdec_compressed_backwards (halfword off)).run s <;> simp_all
  have stageLink : stage.regs.get? .x1 = some (continuation load) :=
    (read_put_other _ _ _ _ (by decide)).trans atLink
  have stageNext : stage.regs.get? .nextPC = some (pc + 2#64) := read_put _ _ _
  have effect : (execute returnInstruction).run stage = .ok (.Retire_Success ()) jumped :=
    run_link_return _ _ _ stageLink stageNext alignedLink stageCompressed stageNoLandingPad
  have retired : (retireFetched execute).run s = .ok true final :=
    retire_compressed execute (halfword off) returnInstruction pc (continuation load) atPC
      rawFetch rawDecoded effect (read_put _ _ _)
  refine ⟨final, obs, ⟨off, member, 2, returnInstruction, apart, atPC, ?_, rfl, retired⟩,
    rfl, read_put _ _ _, ?_⟩
  · rw [fetch_encoded pc off atPC aligned compressed granted]
    exact decoded
  · exact (read_put_other _ _ _ _ (by decide)).trans
      ((read_put_other _ _ _ _ (by decide)).trans (read_put_other _ _ _ _ (by decide)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- Each linked compressed status instruction writes a0 and advances to its return. -/
theorem fetched_status (load : Load .linuxRV) (mapping : LinuxMapping) (s : RAMMachine) (off : Nat)
    (site : off = 234 ∨ off = 238 ∨ off = 242)
    (apart : atOffset load.actualEntry off ≠ continuation load)
    (atPC : s.regs.get? .PC = some (atOffset load.actualEntry off))
    (aligned : Sail.BitVec.access (atOffset load.actualEntry off) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (granted : InitialFetchGranules mapping s (atOffset load.actualEntry off)
      (halfword off) (halfword (off + 2))) :
    let pc := atOffset load.actualEntry off
    let status : Address := if off = 234 then 0 else if off = 238 then 2 else 1
    let t := put (put (put s .nextPC (pc + 2#64)) .x10 status) .PC (pc + 2#64)
    ∃ obs, transition load s obs t ∧ obs.data = [] ∧
      t.regs.get? .PC = some (atOffset load.actualEntry (off + 2)) ∧
      t.regs.get? .x10 = some status := by
  let pc := atOffset load.actualEntry off
  let code : BitVec 6 := if off = 234 then 0 else if off = 238 then 2 else 1
  let status : Address := if off = 234 then 0 else if off = 238 then 2 else 1
  let stage := put s .nextPC (pc + 2#64)
  let written := put stage .x10 status
  let final := put written .PC (pc + 2#64)
  let obs : Obs := ⟨⟨.fetch, pc, if pc.toNat % 4 = 0 then 4 else 2⟩, [], []⟩
  have member : off ∈ offsets := by
    rcases site with rfl | rfl | rfl <;> decide +kernel
  have short : isRVC (halfword off) = true := by
    rcases site with rfl | rfl | rfl <;> decide +kernel
  have fetched := fetch_from_mapping pc (halfword off) (halfword (off + 2))
    atPC aligned compressed ⟨granted.word, granted.low, granted.upper⟩
  have rawFetch : (fetch ()).run s = .ok (.F_RVC (halfword off)) s := by
    rwa [short, if_pos rfl] at fetched
  have decoded := encoded_status_returns s off compressed (by
    rcases site with rfl | rfl | rfl <;> decide)
  have atStatus : (if off = 234 then statusInstruction 0 else if off = 238 then statusInstruction 2
      else if off = 242 then statusInstruction 1 else returnInstruction) = statusInstruction code := by
    rcases site with rfl | rfl | rfl <;> rfl
  rw [atStatus] at decoded
  have rawDecoded : (encdec_compressed_backwards (halfword off)).run s =
      .ok (statusInstruction code) s := by
    unfold encodedInstruction at decoded
    rw [if_pos short, run_map] at decoded
    cases h : (encdec_compressed_backwards (halfword off)).run s <;> simp_all
  have effect : (execute (statusInstruction code)).run stage = .ok (.Retire_Success ()) written := by
    rcases site with rfl | rfl | rfl <;> rfl
  have writtenNext : written.regs.get? .nextPC = some (pc + 2#64) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have retired : (retireFetched execute).run s = .ok true final :=
    retire_compressed execute (halfword off) (statusInstruction code) pc (pc + 2#64) atPC
      rawFetch rawDecoded effect writtenNext
  have observed : (observe pc 2 (statusInstruction code)).run s = .ok obs s := by
    rcases site with rfl | rfl | rfl <;> rfl
  have next : pc + 2#64 = atOffset load.actualEntry (off + 2) := by
    unfold pc atOffset
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  refine ⟨obs, ⟨off, member, 2, statusInstruction code, apart, atPC, ?_, observed, retired⟩,
    rfl, (read_put _ _ _).trans (congrArg some next), ?_⟩
  · rw [fetch_encoded pc off atPC aligned compressed granted]
    exact decoded
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem transition_terminal {load : Load .linuxRV} {s t : RAMMachine} {o : Obs}
    (done : s.regs.get? .PC = some (continuation load)) : ¬ transition load s o t := by
  rintro ⟨offset, _, _, _, apart, pc, _, _, _⟩
  exact apart (Option.some.inj (pc.symm.trans done))

private theorem observed_effects_empty {pc : Quic.RangesAdd.Registered.Word} {width : Nat} {raw : instruction}
    {s : RAMMachine} {o : Obs}
    (observed : (observe pc width raw).run s = .ok o s) : o.effects = [] := by
  unfold observe at observed
  generalize (if pc.toNat % 4 = 0 then 4 else width) = w at observed
  split at observed
  · rw [run_bind] at observed
    split at observed <;> simp at observed
    exact observed.1 ▸ rfl
  · rw [run_bind] at observed
    split at observed <;> simp at observed
    exact observed.1 ▸ rfl
  · cases observed
    rfl

theorem fetched_effects_empty {load : Load .linuxRV} {s t : RAMMachine} {trace : List Obs}
    (run : Quic.CrxTouches.Registered.Chain (transition load) s trace t) :
    trace.flatMap Obs.effects = [] := by
  induction run with
  | nil => rfl
  | next head _ ih =>
    obtain ⟨_, _, _, _, _, _, _, observed, _⟩ := head
    simp [observed_effects_empty observed, ih]

end Quic.RangesAdd.RISCV64
