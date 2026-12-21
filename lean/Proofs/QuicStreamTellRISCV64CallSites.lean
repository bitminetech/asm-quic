import Proofs.QuicStreamTellBranch
import Proofs.QuicStreamTellRISCV64Prologue

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private abbrev rr : BitVec 5 → regidx := .Regidx

private theorem decodedReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

theorem inst90 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 90).run s = .ok (.JAL (-41994,r 1)) s := by
  change (encdec_backwards 0xbf7f50ef).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst120 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 120).run s = .ok (.JAL (-42104,r 1)) s := by
  change (encdec_backwards 0xb89f50ef).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst142 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 142).run s = .ok (.JAL (-41502,r 1)) s := by
  change (encdec_backwards 0xde3f50ef).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst154 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 154).run s = .ok (.JAL (-41610,r 1)) s := by
  change (encdec_backwards 0xd77f50ef).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst220 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 220).run s = .ok (.JAL (-42124,r 1)) s := by
  change (encdec_backwards 0xb75f50ef).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst268 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 268).run s = .ok (.JAL (-42252,r 1)) s := by
  change (encdec_backwards 0xaf5f50ef).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst290 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 290).run s = .ok (.JAL (-41650,r 1)) s := by
  change (encdec_backwards 0xd4ff50ef).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst310 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 310).run s = .ok (.JAL (-43270,r 1)) s := by
  change (encdec_backwards 0xefaf50ef).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst366 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 366).run s = .ok (.JAL (-42926,r 1)) s := by
  change (encdec_backwards 0x853f50ef).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst456 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 456).run s = .ok (.JAL (-42360,r 1)) s := by
  change (encdec_backwards 0xa89f50ef).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst482 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 482).run s = .ok (.JAL (-42466,r 1)) s := by
  change (encdec_backwards 0xa1ff50ef).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst504 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 504).run s = .ok (.JAL (-41864,r 1)) s := by
  change (encdec_backwards 0xc79f50ef).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst544 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 544).run s = .ok (.JAL (-42448,r 1)) s := by
  change (encdec_backwards 0xa31f50ef).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst574 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 574).run s = .ok (.JAL (-42558,r 1)) s := by
  change (encdec_backwards 0x9c3f50ef).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst596 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 596).run s = .ok (.JAL (-41956,r 1)) s := by
  change (encdec_backwards 0xc1df50ef).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst644 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 644).run s = .ok (.JAL (-42548,r 1)) s := by
  change (encdec_backwards 0x9cdf50ef).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst674 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 674).run s = .ok (.JAL (-42658,r 1)) s := by
  change (encdec_backwards 0x95ff50ef).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst694 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 694).run s = .ok (.JAL (-42054,r 1)) s := by
  change (encdec_backwards 0xbbbf50ef).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst726 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 726).run s = .ok (.JAL (298,r 1)) s := by
  change (encdec_backwards 0x12a000ef).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst854 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 854).run s = .ok (.JAL (-4406,r 1)) s := by
  change (encdec_backwards 0xecbfe0ef).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered

variable {a : Invocation} {s : RAMMachine}
variable {load : Load .linuxRV}

def callStep (base : Address) (off : Nat) (dest : Address) (s : RAMMachine) : RAMMachine :=
  put (put (put (stage base off s) .nextPC dest) .x1 (address base (off+4))) .PC dest

theorem one_call {origin : RAMMachine} (e : Loaded load a) {i : Nat} (h : At (a := a) (origin := origin) load s i)
    (site : i ∈ rvSites) (width : instructionWidth i = 4)
    {op : instruction} (dec : (decodeAt i).run s = .ok op s)
    (delta : BitVec 21) (encoding : Quic.HeapFree.RISCV64.expand (expand op) =
      .JAL (delta, r 1)) (dest : Address)
    (target : (buffers a).entry + BitVec.ofNat 64 i + sign_extend (m := 64) delta = dest)
    (align : dest.toNat % 4 = 0) :
    let t := callStep load.actualEntry i dest s
    Runs a [observe (address load.actualEntry i) i s] s t ∧
      t.regs.get? .PC = some dest ∧ CallFrame a t origin ∧
      t.regs.get? .x1 = some (address (buffers a).entry (i+4)) := by
  let st := stage load.actualEntry i s
  have f := h.frame.next (address load.actualEntry i + BitVec.ofNat 64 (instructionWidth i))
  have pc : st.regs.get? .PC = some (address load.actualEntry i) :=
    (read_put_other _ _ _ _ (by decide)).trans h.pc
  have next : st.regs.get? .nextPC = some (address load.actualEntry (i+4)) := by
    unfold st stage
    rw [read_put,address,address,width,BitVec.add_assoc,BitVec.ofNat_add]
  have aligned : Sail.BitVec.access dest 0 = 0#1 := halfword_aligned_of_toNat _ (by omega)
  rw [show (buffers a).entry = load.actualEntry from e.located.entry] at target
  change address load.actualEntry i + sign_extend (m := 64) delta = dest at target
  have effect := callEffect st _ _ delta pc next (target.symm ▸ aligned) (e.controls _ f).2.1
  rw [target] at effect
  have ran := retire_linked_at e h site dec dest (after :=
    put (put st .nextPC dest) .x1 (address load.actualEntry (i+4))) (by
      unfold executeLeaf
      rw [encoding]
      exact effect)
    ((read_put_other _ .x1 .nextPC _ (by decide)).trans (read_put _ _ _))
  refine ⟨⟨ran, ((((Quic.HeapAlloc.RISCV64.KeepsRegs.refl s).set _ _).set _ _).set _ _).set _ _⟩,
    read_put _ _ _,((f.next _).update _ _ (by simp [duringCall])).pc _,?_⟩
  rw [show (buffers a).entry = load.actualEntry from e.located.entry]
  exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem HasWord.callKeep {k i : Nat} {v dest base : Address}
    (h : HasWord s k v) (diff : xreg k ≠ .x1) : HasWord (callStep base i dest s) k v := by
  have p : xreg k ≠ .PC := by unfold xreg; split <;> decide
  have n : xreg k ≠ .nextPC := by unfold xreg; split <;> decide
  unfold HasWord at *
  split at h <;> rename_i test
  · simpa only [if_pos test] using h
  simpa only [if_neg test,callStep,stage,read_put_other _ _ _ _ p,read_put_other _ _ _ _ n,
    read_put_other _ _ _ _ diff] using h

end Quic.StreamTell.RISCV64
