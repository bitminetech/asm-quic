import Requirements.QuicVlenRISCV64
import Proofs.QuicVlenRISCV64Decode
import Proofs.QuicVlenReference
import Proofs.RISCV64StableRAM
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.Vlen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

private abbrev r : BitVec 5 → regidx := .Regidx

theorem fetch_at (c : EntryContext) (entry : Entry c) (s : RAMMachine)
    (frame : ProtectedFrame c.footprint c.initial s)
    (offset : Nat) (site : offset ∈ sites)
    (pc : s.regs.get? .PC = some (c.base + BitVec.ofNat 64 offset)) :
    let half := halfword offset
    let high := if offset = 46 then c.upper else halfword (offset + 2)
    (fetch ()).run s = .ok (if isRVC half then .F_RVC half else .F_Base (high ++ half)) s := by
  have even : offset % 2 = 0 := by
    simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at site
    rcases site with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      subst offset <;> decide
  have aligned : Sail.BitVec.access (c.base + BitVec.ofNat 64 offset) 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod, entry.baseAligned,
      Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), even]
  exact fetch_from_initial_frame entry.platform frame _ _ _ (entry.codeScope offset site).1
    (entry.codeScope offset site).2.1 (entry.codeScope offset site).2.2 (entry.fetchAt offset site) entry.misa pc aligned

theorem execute_li (s : RAMMachine) (imm : BitVec 12) :
    (execute_ITYPE imm (r 0) (r 6) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x6 (sign_extend (m := 64) imm)) := by
  have rx : (rX_bits (r 0)).run s = .ok 0 s := rfl
  simp only [execute_ITYPE, run_bind, run_pure, rx]
  erw [BitVec.zero_add]
  rfl

theorem execute_const_lui (s : RAMMachine) (imm : BitVec 20) :
    (execute_UTYPE imm (r 6) .LUI).run s =
      .ok (.Retire_Success ()) (put s .x6 (sign_extend (m := 64) (imm +++ 0#12))) := rfl

theorem execute_width (s : RAMMachine) (imm : BitVec 12) :
    (execute_ITYPE imm (r 0) (r 5) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x5 (sign_extend (m := 64) imm)) := by
  have rx : (rX_bits (r 0)).run s = .ok 0 s := rfl
  simp only [execute_ITYPE, run_bind, run_pure, rx]
  erw [BitVec.zero_add]
  rfl

theorem execute_compare (s : RAMMachine) (imm : BitVec 13) (pc a b : Address)
    (pcReg : s.regs.get? .PC = some pc)
    (aReg : s.regs.get? .x5 = some a) (bReg : s.regs.get? .x6 = some b)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1) :
    (execute_BTYPE imm (r 6) (r 5) .BLTU).run s =
      .ok (.Retire_Success ())
        (if a.toNat < b.toNat then put s .nextPC (pc + sign_extend (m := 64) imm) else s) := by
  have readA : (rX_bits (r 5)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 a aReg]
  have readB : (rX_bits (r 6)).run s = .ok b s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 b bReg]
  simp only [execute_BTYPE, run_bind, readA, readB, run_pure]
  have cond : zopz0zI_u a b = decide (a.toNat < b.toNat) := by
    simp [zopz0zI_u, Sail.BitVec.toNatInt]
  rw [cond]
  by_cases taken : a.toNat < b.toNat
  · simpa only [taken, decide_true, if_true, run_bind, run_read s .PC pc pcReg] using
      permit_jump s (pc + sign_extend (m := 64) imm) aligned compressed
  · simp only [taken, decide_false, Bool.false_eq_true, if_false, run_pure]
    rfl

theorem execute_direct_jump (s : RAMMachine) (imm : BitVec 21) (pc next : Address)
    (pcReg : s.regs.get? .PC = some pc) (nextReg : s.regs.get? .nextPC = some next)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1) :
    (execute_JAL imm (r 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC (pc + sign_extend (m := 64) imm)) := by
  have readNext : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next nextReg
  simp only [execute_JAL, run_bind, readNext, run_read s .PC pc pcReg, run_pure,
    permit_jump s _ aligned compressed]
  rfl

theorem run_cons (s t : RAMMachine) (pc : Address) (n : Nat)
    (pcReg : s.regs.get? .PC = some pc)
    (step : (retireFetched executeSite).run s = .ok true t) :
    (run (n + 1)).run s = ((run n >>= fun pcs =>
      pure (pcs.map (pc :: ·)) : SailM (Option (List Address)))).run t := by
  have read : (get_arch_pc ()).run s = .ok pc s := run_read s .PC pc pcReg
  simp only [run, run_bind, read, step, if_true]

theorem load_word (s : RAMMachine) (data : BitVec 64)
    (read : (vmem_read (r 10) 0 8 (.Load .Data) false false false).run s =
      .ok (.Ok data) s) :
    (execute_LOAD 0 (r 10) (r 5) false 8).run s =
      .ok (.Retire_Success ()) (put s .x5 data) := by
  have assertWidth : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  have imm : sign_extend (m := 64) (0 : BitVec 12) = 0#64 := rfl
  simp only [execute_LOAD, run_bind, assertWidth, imm]
  erw [read]
  simp only [run_bind]
  erw [show extend_value false data = data from BitVec.signExtend_eq data]
  rfl

theorem return_to_link (s : RAMMachine) (target next : BitVec 64)
    (atLink : s.regs.get? .x1 = some target) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (noLandingPad : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (execute_JALR 0 (r 1) (r 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have rd : (rX_bits (r 1)).run s = .ok target s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x1 target atLink]
  have elp : (update_elp_state (r 1)).run s = .ok () s := by
    simp [update_elp_state, noLandingPad]
  have zeroOffset : (sign_extend (m := 64) (0 : BitVec 12)) = 0#64 := rfl
  have mask : Sail.BitVec.update target 0 0#1 = target := by
    have hMask : Sail.BitVec.update target 0 0#1 = target &&& ~~~1#64 := by
      simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', BitVec.and_comm]
    rw [hMask]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have lsb : target.getLsbD 0 = false := by
      change BitVec.ofBool (target.getLsbD 0) = 0#1 at aligned
      cases h : target.getLsbD 0 <;> simp_all
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_one]
    by_cases zero : i = 0
    · subst i
      rw [lsb]
      rfl
    · simp [zero, hi]
  simp only [execute_JALR, run_bind, run_pure, elp, nr, rd, zeroOffset, BitVec.add_zero, mask,
    permit_jump s target aligned compressed]
  rfl

/-- Load from mapped RAM, given the platform's translation and access grants. -/
theorem load_mapped (s : RAMMachine) (mapping : Quic.RISCV64.LinuxRAM.LinuxMapping)
    (pointer : BitVec 64) (status : BitVec 64) (mode : SATPMode)
    (source : (rX_bits (r 10)).run s = .ok pointer s)
    (unmasked : (transform_effective_address (.Virtaddr pointer) (.Load .Data)).run s =
      .ok (.Virtaddr pointer) s)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (translation : (translationMode .User).run s = .ok mode s)
    (ram : Quic.RISCV64.LinuxRAM.OrdinaryRead mapping s pointer 8 (.Load .Data))
    (aligned : pointer.toNat % 8 = 0) :
    (execute_LOAD 0 (r 10) (r 5) false 8).run s =
      .ok (.Retire_Success ()) (put s .x5 (Quic.RISCV64.LinuxRAM.mappedBytes mapping pointer 8)) := by
  have unmasked' : (transform_effective_address (.Virtaddr (pointer + 0#64)) (.Load .Data)).run s =
      .ok (.Virtaddr (pointer + 0#64)) s := by simpa using unmasked
  have ram' : Quic.RISCV64.LinuxRAM.OrdinaryRead mapping s (pointer + 0#64) 8 (.Load .Data) := by
    simpa using ram
  have aligned' : (pointer + 0#64).toNat % 8 = 0 := by simpa using aligned
  have grant := Quic.RISCV64.LinuxRAM.registerWordRead (r 10) source unmasked' status mode
    atStatus mp user translation ram' aligned'
  simp only [BitVec.add_zero] at grant
  exact load_word s _ grant

theorem execute_store64 (s t : RAMMachine) (data : BitVec 64)
    (read : (rX_bits (r 5)).run s = .ok data s)
    (write : (vmem_write (r 11) 0 8 data (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE 0 (r 5) (r 11) 8).run s = .ok (.Retire_Success ()) t := by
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
theorem store64_mapped (s : RAMMachine) (address physical data : BitVec 64)
    (ram : Quic.RISCV64.WordRAM.OrdinaryWordWrite s address physical)
    (aligned : address.toNat % 8 = 0)
    (pointer : s.regs.get? .x11 = some address)
    (source : s.regs.get? .x5 = some data) :
    (execute_STORE 0 (r 5) (r 11) 8).run s =
      .ok (.Retire_Success ()) (Quic.RISCV64.WordRAM.patchWord s physical data) := by
  have rp : (rX_bits (r 11)).run s = .ok address s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 address pointer]
  have rd : (rX_bits (r 5)).run s = .ok data s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 data source]
  have unm := ram.unmasked
  have writes := Quic.RISCV64.WordRAM.virtualWordWrite ram aligned data
  have access : (vmem_write (r 11) 0 8 data (.Store .Data) false false false).run s =
      .ok (.Ok true) (Quic.RISCV64.WordRAM.patchWord s physical data) := by
    change (rX_bits (.Regidx 11#5)).run s = .ok address s at rp
    simp only [EStateM.run] at rp unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, rp, unm, writes,
      SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  exact execute_store64 s _ data rd access


abbrev addr (c : EntryContext) (offset : Nat) : Address := c.base + BitVec.ofNat 64 offset

def Ready (c : EntryContext) (s : RAMMachine) (offset : Nat) : Prop :=
  ProtectedFrame c.footprint c.initial s ∧ s.regs.get? .PC = some (addr c offset)

def At (s : RAMMachine) (c : EntryContext) (offset : Nat) (t : RAMMachine) : Prop :=
  s.regs.get? .PC = some (addr c offset) ∧ (retireFetched executeSite).run s = .ok true t

theorem retire_at_base {c : EntryContext} (entry : Entry c) {s after : RAMMachine}
    {off : Nat} (ready : Ready c s off) (site : off ∈ sites)
    (word : BitVec 32)
    (header : isRVC (halfword off) = false)
    (image : (if off = 46 then c.upper else halfword (off + 2)) +++ halfword off = word)
    (ins : instruction)
    (decoded : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
      (encdec_backwards word).run s = .ok ins s)
    (effect : (executeSite ins).run (put s .nextPC (addr c off + 4#64)) =
      .ok (.Retire_Success ()) after)
    {next : Address} (nextPC : after.regs.get? .nextPC = some next) :
    At s c off (put after .PC next) := by
  have fetched := fetch_at c entry s ready.1 off site ready.2
  have baseFetch : (fetch ()).run s = .ok (.F_Base word) s := by
    dsimp only at fetched
    rw [header] at fetched
    simp only [Bool.false_eq_true, if_false] at fetched
    rw [image] at fetched
    exact fetched
  exact ⟨ready.2, retire_base executeSite word ins _ _ ready.2 baseFetch
    (decoded (landing_disabled_of_frame ready.1 entry.misa entry.supervisor entry.machine entry.privilege))
    effect nextPC⟩

theorem retire_at_compressed {c : EntryContext} (entry : Entry c) {s after : RAMMachine}
    {off : Nat} (ready : Ready c s off) (site : off ∈ sites)
    (word : BitVec 16)
    (header : isRVC (halfword off) = true)
    (image : halfword off = word)
    (ins : instruction)
    (decoded : (currentlyEnabled .Ext_Zca).run s = .ok true s →
      (encdec_compressed_backwards word).run s = .ok ins s)
    (effect : (executeSite ins).run (put s .nextPC (addr c off + 2#64)) =
      .ok (.Retire_Success ()) after)
    {next : Address} (nextPC : after.regs.get? .nextPC = some next) :
    At s c off (put after .PC next) := by
  have fetched := fetch_at c entry s ready.1 off site ready.2
  have compressedFetch : (fetch ()).run s = .ok (.F_RVC word) s := by
    dsimp only at fetched
    rw [header] at fetched
    rw [image] at fetched
    exact fetched
  exact ⟨ready.2, retire_compressed executeSite word ins _ _ ready.2 compressedFetch
    (decoded (zca_of_frame ready.1 entry.misa)) effect nextPC⟩

theorem offset_add (c : EntryContext) (off inc : Nat) :
    addr c off + BitVec.ofNat 64 inc = addr c (off + inc) := by
  change _ = c.base + BitVec.ofNat 64 (off + inc)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]

theorem align_addr (c : EntryContext) (entry : Entry c) (offset : Nat) (even : offset % 2 = 0) :
    Sail.BitVec.access (addr c offset) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod, entry.baseAligned,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), even]

def advance (s : RAMMachine) (pc : Address) : RAMMachine := put (put s .nextPC pc) .PC pc

def setThenAdvance (s : RAMMachine) (pc : Address) (reg : Register)
    (v : RegisterType reg) : RAMMachine :=
  put (put (put s .nextPC pc) reg v) .PC pc

def redirect (s : RAMMachine) (initialPC nextPC : Address) : RAMMachine :=
  put (put (put s .nextPC initialPC) .nextPC nextPC) .PC nextPC

def storeThenAdvance (s : RAMMachine) (next physical selected : Address) : RAMMachine :=
  put (patchWord (put s .nextPC next) physical selected) .PC next

theorem next_advance {c : EntryContext} {s : RAMMachine} {off next : Nat}
    (ready : Ready c s off) : Ready c (advance s (addr c next)) next := by
  exact ⟨frame_trans ready.1 (frame_trans (frame_put _ _ .nextPC _ (by simp [ScratchRegister]))
      (frame_put _ _ .PC _ (by simp [ScratchRegister]))), read_put _ _ _⟩

theorem next_write {c : EntryContext} {s : RAMMachine} {off next : Nat}
    (ready : Ready c s off) (reg : Register) (v : RegisterType reg) (scratch : ScratchRegister reg) :
    Ready c (setThenAdvance s (addr c next) reg v) next := by
  exact ⟨frame_trans ready.1 (frame_three_registers _ _ .nextPC _ (by simp [ScratchRegister]) reg v scratch
      .PC _ (by simp [ScratchRegister])), read_put _ _ _⟩

theorem next_redirect {c : EntryContext} {s : RAMMachine} {off next fallthrough : Nat}
    (ready : Ready c s off) : Ready c (redirect s (addr c fallthrough) (addr c next)) next := by
  exact ⟨frame_trans ready.1 (frame_three_registers _ _ .nextPC _ (by simp [ScratchRegister])
      .nextPC _ (by simp [ScratchRegister]) .PC _ (by simp [ScratchRegister])), read_put _ _ _⟩

theorem next_store {c : EntryContext} (entry : Entry c) {s : RAMMachine} {off next : Nat}
    (ready : Ready c s off) (selected : Address) :
    Ready c (storeThenAdvance s (addr c next) c.physical selected) next := by
  have first := frame_put c.footprint s .nextPC (addr c next) (by simp [ScratchRegister])
  let staged := put s .nextPC (addr c next)
  have write := frame_patchWord c.footprint staged c.physical selected entry.outputUnprotected
  have pc := frame_put c.footprint (patchWord staged c.physical selected) .PC (addr c next) (by simp [ScratchRegister])
  exact ⟨frame_trans ready.1 (frame_trans first (frame_trans write pc)), read_put _ _ _⟩

inductive Retired (c : EntryContext) : RAMMachine → List Nat → RAMMachine → Prop where
  | nil (s : RAMMachine) : Retired c s [] s
  | cons {s t u : RAMMachine} {offset : Nat} {rest : List Nat} :
      At s c offset t → Retired c t rest u → Retired c s (offset :: rest) u

theorem run_retired {c : EntryContext} {s t : RAMMachine} {offsets : List Nat}
    (retired : Retired c s offsets t) :
    (run offsets.length).run s = .ok (some (offsets.map (addr c))) t := by
  induction retired with
  | nil => rfl
  | cons step _ ih =>
    simp only [List.length_cons, List.map_cons, run_cons _ _ _ _ step.1 step.2, run_bind, ih, run_pure]
    rfl

/-- The staged nextPC update is the only change before the input read. -/
theorem load_at_entry (c : EntryContext) (entry : Entry c) :
    At c.initial c 0 (setThenAdvance c.initial (addr c 4) .x5 (value c)) := by
  have ready : Ready c c.initial 0 := ⟨frame_refl _ _, by simpa [addr] using entry.pc⟩
  let staged := put c.initial .nextPC (addr c 4)
  have stagedFrame := frame_put c.footprint c.initial .nextPC (addr c 4) (by simp [ScratchRegister])
  have pointer : staged.regs.get? .x10 = some c.input :=
    (read_put_other _ _ _ _ (by decide)).trans entry.inputReg
  have source : (rX_bits (r 10)).run staged = .ok c.input staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x10 _ pointer]
  have unmasked := entry.platform.transformLoad c.initial staged c.input stagedFrame.1 entry.unmasked
  have status : staged.regs.get? .mstatus = some c.status :=
    (stagedFrame.1 .mstatus (by simp [ScratchRegister])).symm.trans entry.statusReg
  have user : staged.regs.get? .cur_privilege = some .User :=
    (stagedFrame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans entry.privilege
  have mode := entry.platform.userMode c.initial staged c.mode stagedFrame.1 entry.modeGrant
  have ram := entry.platform.transport c.initial staged c.input 8 _ stagedFrame.1 stagedFrame.2
    entry.inputScope entry.read
  refine retire_at_base entry ready (by decide) 0x00053283 (by decide) (by simp only [show 0 ≠ 46 by decide, if_false]; decide)
    (.LOAD (0, r 10, r 5, false, 8)) (decode_0 c.initial) ?_ ?_
  · rw [show addr c 0 + 4#64 = addr c 4 from offset_add c 0 4]
    change (execute_LOAD 0 (r 10) (r 5) false 8).run staged = _
    exact load_mapped staged c.mapping c.input c.status c.mode source unmasked status entry.mp
      user mode ram entry.inputAligned
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem compare_at {c : EntryContext} (entry : Entry c) {s : RAMMachine} {off target : Nat}
    (ready : Ready c s off) (site : off ∈ sites)
    (word : BitVec 32) (header : isRVC (halfword off) = false)
    (image : (if off = 46 then c.upper else halfword (off + 2)) +++ halfword off = word)
    (imm : BitVec 13) (legal : imm = 22 ∨ imm = 20 ∨ imm = 16)
    (decoded : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
      (encdec_backwards word).run s = .ok (.BTYPE (imm, r 6, r 5, .BLTU)) s)
    (dest : addr c off + sign_extend (m := 64) imm = addr c target)
    (even : target % 2 = 0)
    (a b : Address) (aReg : s.regs.get? .x5 = some a) (bReg : s.regs.get? .x6 = some b) :
    At s c off (if a.toNat < b.toNat then redirect s (addr c (off + 4)) (addr c target)
      else advance s (addr c (off + 4))) := by
  let staged := put s .nextPC (addr c (off + 4))
  have stagedFrame := frame_trans ready.1
    (frame_put c.footprint s .nextPC (addr c (off + 4)) (by simp [ScratchRegister]))
  have pcReg : staged.regs.get? .PC = some (addr c off) :=
    (read_put_other _ _ _ _ (by decide)).trans ready.2
  have aReg' : staged.regs.get? .x5 = some a :=
    (read_put_other _ _ _ _ (by decide)).trans aReg
  have bReg' : staged.regs.get? .x6 = some b :=
    (read_put_other _ _ _ _ (by decide)).trans bReg
  have compressed := zca_of_frame stagedFrame entry.misa
  have aligned : Sail.BitVec.access (addr c off + sign_extend (m := 64) imm) 0 = 0#1 :=
    dest.symm ▸ align_addr c entry target even
  have result := execute_compare staged imm (addr c off) a b pcReg aReg' bReg' compressed aligned
  rw [dest] at result
  have dispatch : executeSite (.BTYPE (imm, r 6, r 5, .BLTU)) =
      execute_BTYPE imm (r 6) (r 5) .BLTU := by
    rcases legal with rfl | rfl | rfl <;> rfl
  by_cases taken : a.toNat < b.toNat
  · simp only [taken, if_true] at result ⊢
    refine retire_at_base entry ready site word header image _ decoded ?_ (read_put _ _ _)
    rw [dispatch, offset_add c off 4]
    exact result
  · simp only [taken, if_false] at result ⊢
    refine retire_at_base entry ready site word header image _ decoded ?_ (read_put _ _ _)
    rw [dispatch, offset_add c off 4]
    exact result

theorem jump_at {c : EntryContext} (entry : Entry c) {s : RAMMachine} {off target : Nat}
    (ready : Ready c s off) (site : off ∈ sites)
    (word : BitVec 16) (header : isRVC (halfword off) = true) (image : halfword off = word)
    (imm : BitVec 11) (legal : imm = 2 ∨ imm = 4 ∨ imm = 6)
    (decoded : (currentlyEnabled .Ext_Zca).run s = .ok true s →
      (encdec_compressed_backwards word).run s = .ok (.C_J imm) s)
    (dest : addr c off + sign_extend (m := 64) (sign_extend (m := 21) (imm +++ 0#1)) = addr c target)
    (even : target % 2 = 0) :
    At s c off (redirect s (addr c (off + 2)) (addr c target)) := by
  let staged := put s .nextPC (addr c (off + 2))
  have stagedFrame := frame_trans ready.1
    (frame_put c.footprint s .nextPC (addr c (off + 2)) (by simp [ScratchRegister]))
  have pcReg : staged.regs.get? .PC = some (addr c off) :=
    (read_put_other _ _ _ _ (by decide)).trans ready.2
  have compressed := zca_of_frame stagedFrame entry.misa
  have aligned : Sail.BitVec.access
      (addr c off + sign_extend (m := 64) (sign_extend (m := 21) (imm +++ 0#1))) 0 = 0#1 :=
    dest.symm ▸ align_addr c entry target even
  have result := execute_direct_jump staged (sign_extend (m := 21) (imm +++ 0#1)) (addr c off)
    (addr c (off + 2)) pcReg (read_put _ _ _) compressed aligned
  rw [dest] at result
  have dispatch : executeSite (.C_J imm) =
      execute_JAL (sign_extend (m := 21) (imm +++ 0#1)) (r 0) := by rcases legal with rfl | rfl | rfl <;> rfl
  refine retire_at_compressed entry ready site word header image _ decoded ?_ (read_put _ _ _)
  rw [dispatch, offset_add c off 2]
  exact result

theorem store_at {c : EntryContext} (entry : Entry c) {s : RAMMachine}
    (ready : Ready c s 40) (pointer : s.regs.get? .x11 = some c.output)
    (selected : Address) (source : s.regs.get? .x5 = some selected) :
    At s c 40 (storeThenAdvance s (addr c 44) c.physical selected) := by
  let staged := put s .nextPC (addr c 44)
  have framed := frame_trans ready.1 (frame_put c.footprint s .nextPC (addr c 44) (by simp [ScratchRegister]))
  have ram := entry.wordRAM.transport c.initial staged c.output c.physical framed entry.write
  have ptr : staged.regs.get? .x11 = some c.output :=
    (read_put_other _ _ _ _ (by decide)).trans pointer
  have src : staged.regs.get? .x5 = some selected :=
    (read_put_other _ _ _ _ (by decide)).trans source
  refine retire_at_base entry ready (by decide) 0x0055b023 (by decide) (by simp only [show 40 ≠ 46 by decide, if_false]; decide)
    (.STORE (0, r 5, r 11, 8)) (decode_40 s) ?_ ?_
  · rw [show addr c 40 + 4#64 = addr c 44 from offset_add c 40 4]
    change (execute_STORE 0 (r 5) (r 11) 8).run staged = _
    exact store64_mapped staged c.output c.physical selected ram entry.outputAligned ptr src
  · exact read_put _ _ _

theorem return_at {c : EntryContext} (entry : Entry c) {s : RAMMachine}
    (ready : Ready c s 46) (link : s.regs.get? .x1 = some c.target) :
    At s c 46 (redirect s (addr c 48) c.target) := by
  let staged := put s .nextPC (addr c 48)
  have framed := frame_trans ready.1 (frame_put c.footprint s .nextPC (addr c 48) (by simp [ScratchRegister]))
  have stagedLink : staged.regs.get? .x1 = some c.target :=
    (read_put_other _ _ _ _ (by decide)).trans link
  have compressed := zca_of_frame framed entry.misa
  have landing := landing_disabled_of_frame framed entry.misa entry.supervisor entry.machine entry.privilege
  refine retire_at_compressed entry ready (by decide) 0x8082 (by decide) (by decide) (.C_JR (r 1))
    (decode_46 s) ?_ (read_put _ _ _)
  rw [show addr c 46 + 2#64 = addr c 48 from offset_add c 46 2]
  change (execute_JALR 0 (r 1) (r 0)).run staged = _
  exact return_to_link staged c.target _ stagedLink (read_put _ _ _) entry.targetAligned compressed landing

theorem immediate_4 {c : EntryContext} (entry : Entry c) {s : RAMMachine}
    (ready : Ready c s 4) :
    At s c 4 (setThenAdvance s (addr c 8) .x6 64) := by
  refine retire_at_base entry ready (by decide) 0x04000313 (by decide)
    (by simp only [show 4 ≠ 46 by decide, if_false]; decide) (.ITYPE (64, r 0, r 6, .ADDI)) (decode_4 s) ?_ ?_
  · rw [show addr c 4 + 4#64 = addr c 8 from offset_add c 4 4]
    change (execute_ITYPE 64 (r 0) (r 6) .ADDI).run _ = _
    exact execute_li _ 64
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem immediate_12 {c : EntryContext} (entry : Entry c) {s : RAMMachine}
    (ready : Ready c s 12) :
    At s c 12 (setThenAdvance s (addr c 14) .x6 16384) := by
  refine retire_at_compressed entry ready (by decide) 0x6311 (by decide)
    (by decide) (.C_LUI (4, r 6)) (decode_12 s) ?_ ?_
  · rw [show addr c 12 + 2#64 = addr c 14 from offset_add c 12 2]
    change (execute_UTYPE 4 (r 6) .LUI).run _ = _
    exact execute_const_lui _ 4
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem immediate_18 {c : EntryContext} (entry : Entry c) {s : RAMMachine}
    (ready : Ready c s 18) :
    At s c 18 (setThenAdvance s (addr c 22) .x6 1073741824) := by
  refine retire_at_base entry ready (by decide) 0x40000337 (by decide)
    (by simp only [show 18 ≠ 46 by decide, if_false]; decide) (.UTYPE (262144, r 6, .LUI)) (decode_18 s) ?_ ?_
  · rw [show addr c 18 + 4#64 = addr c 22 from offset_add c 18 4]
    change (execute_UTYPE 262144 (r 6) .LUI).run _ = _
    exact execute_const_lui _ 262144
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem immediate_26 {c : EntryContext} (entry : Entry c) {s : RAMMachine}
    (ready : Ready c s 26) :
    At s c 26 (setThenAdvance s (addr c 28) .x5 8) := by
  refine retire_at_compressed entry ready (by decide) 0x42a1 (by decide)
    (by decide) (.C_LI (8, r 5)) (decode_26 s) ?_ ?_
  · rw [show addr c 26 + 2#64 = addr c 28 from offset_add c 26 2]
    change (execute_ITYPE 8 (r 0) (r 5) .ADDI).run _ = _
    exact execute_width _ 8
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem immediate_30 {c : EntryContext} (entry : Entry c) {s : RAMMachine}
    (ready : Ready c s 30) :
    At s c 30 (setThenAdvance s (addr c 32) .x5 1) := by
  refine retire_at_compressed entry ready (by decide) 0x4285 (by decide)
    (by decide) (.C_LI (1, r 5)) (decode_30 s) ?_ ?_
  · rw [show addr c 30 + 2#64 = addr c 32 from offset_add c 30 2]
    change (execute_ITYPE 1 (r 0) (r 5) .ADDI).run _ = _
    exact execute_width _ 1
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem immediate_34 {c : EntryContext} (entry : Entry c) {s : RAMMachine}
    (ready : Ready c s 34) :
    At s c 34 (setThenAdvance s (addr c 36) .x5 2) := by
  refine retire_at_compressed entry ready (by decide) 0x4289 (by decide)
    (by decide) (.C_LI (2, r 5)) (decode_34 s) ?_ ?_
  · rw [show addr c 34 + 2#64 = addr c 36 from offset_add c 34 2]
    change (execute_ITYPE 2 (r 0) (r 5) .ADDI).run _ = _
    exact execute_width _ 2
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem immediate_38 {c : EntryContext} (entry : Entry c) {s : RAMMachine}
    (ready : Ready c s 38) :
    At s c 38 (setThenAdvance s (addr c 40) .x5 4) := by
  refine retire_at_compressed entry ready (by decide) 0x4291 (by decide)
    (by decide) (.C_LI (4, r 5)) (decode_38 s) ?_ ?_
  · rw [show addr c 38 + 2#64 = addr c 40 from offset_add c 38 2]
    change (execute_ITYPE 4 (r 0) (r 5) .ADDI).run _ = _
    exact execute_width _ 4
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem immediate_44 {c : EntryContext} (entry : Entry c) {s : RAMMachine}
    (ready : Ready c s 44) :
    At s c 44 (setThenAdvance s (addr c 46) .x10 0) := by
  refine retire_at_compressed entry ready (by decide) 0x4501 (by decide)
    (by decide) (.C_LI (0, r 10)) (decode_44 s) ?_ ?_
  · rw [show addr c 44 + 2#64 = addr c 46 from offset_add c 44 2]
    change (execute_ITYPE 0 (r 0) (r 10) .ADDI).run _ = _
    rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem compare_8 {c : EntryContext} (entry : Entry c) {s : RAMMachine}
    (ready : Ready c s 8) (a b : Address)
    (aReg : s.regs.get? .x5 = some a) (bReg : s.regs.get? .x6 = some b) :
    At s c 8 (if a.toNat < b.toNat then redirect s (addr c 12) (addr c 30)
      else advance s (addr c 12)) :=
  compare_at entry ready (by decide) 0x0062eb63 (by decide)
    (by simp only [show 8 ≠ 46 by decide, if_false]; decide)
    22 (by decide) (decode_8 s) (offset_add c 8 22) (by decide) a b aReg bReg

theorem compare_14 {c : EntryContext} (entry : Entry c) {s : RAMMachine}
    (ready : Ready c s 14) (a b : Address)
    (aReg : s.regs.get? .x5 = some a) (bReg : s.regs.get? .x6 = some b) :
    At s c 14 (if a.toNat < b.toNat then redirect s (addr c 18) (addr c 34)
      else advance s (addr c 18)) :=
  compare_at entry ready (by decide) 0x0062ea63 (by decide)
    (by simp only [show 14 ≠ 46 by decide, if_false]; decide)
    20 (by decide) (decode_14 s) (offset_add c 14 20) (by decide) a b aReg bReg

theorem compare_22 {c : EntryContext} (entry : Entry c) {s : RAMMachine}
    (ready : Ready c s 22) (a b : Address)
    (aReg : s.regs.get? .x5 = some a) (bReg : s.regs.get? .x6 = some b) :
    At s c 22 (if a.toNat < b.toNat then redirect s (addr c 26) (addr c 38)
      else advance s (addr c 26)) :=
  compare_at entry ready (by decide) 0x0062e863 (by decide)
    (by simp only [show 22 ≠ 46 by decide, if_false]; decide)
    16 (by decide) (decode_22 s) (offset_add c 22 16) (by decide) a b aReg bReg

theorem jump_28 {c : EntryContext} (entry : Entry c) {s : RAMMachine}
    (ready : Ready c s 28) : At s c 28 (redirect s (addr c 30) (addr c 40)) :=
  jump_at entry ready (by decide) 0xa031 (by decide) (by decide) 6 (by decide)
    (decode_28 s) (offset_add c 28 12) (by decide)

theorem jump_32 {c : EntryContext} (entry : Entry c) {s : RAMMachine}
    (ready : Ready c s 32) : At s c 32 (redirect s (addr c 34) (addr c 40)) :=
  jump_at entry ready (by decide) 0xa021 (by decide) (by decide) 4 (by decide)
    (decode_32 s) (offset_add c 32 8) (by decide)

theorem jump_36 {c : EntryContext} (entry : Entry c) {s : RAMMachine}
    (ready : Ready c s 36) : At s c 36 (redirect s (addr c 38) (addr c 40)) :=
  jump_at entry ready (by decide) 0xa011 (by decide) (by decide) 2 (by decide)
    (decode_36 s) (offset_add c 36 4) (by decide)

def registersPreserved (s t : RAMMachine) : Prop :=
  ∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x10 → reg ≠ .x5 → reg ≠ .x6 →
    t.regs.get? reg = s.regs.get? reg

def finished (c : EntryContext) (t : RAMMachine) (selected : Address) : Prop :=
  t.mem = (patchWord c.initial c.physical selected).mem ∧
  t.regs.get? .x10 = some 0 ∧ t.regs.get? .PC = some c.target ∧ registersPreserved c.initial t

theorem registers_patchWord (s : RAMMachine) (physical selected : Address) :
    (patchWord s physical selected).regs = s.regs := by
  rfl

theorem memory_patchWord_congr (s t : RAMMachine) (physical selected : Address) (same : s.mem = t.mem) :
    (patchWord s physical selected).mem = (patchWord t physical selected).mem := by
  change _ = _
  unfold patchWord
  generalize List.range 8 = indices
  induction indices generalizing s t with
  | nil => exact same
  | cons i is ih =>
    apply ih
    simp [patchRAM, same]

theorem prefix_append {c : EntryContext} {s t u : RAMMachine} {a b : List Nat}
    (first : Retired c s a t) (second : Retired c t b u) :
    Retired c s (a ++ b) u := by
  induction first with
  | nil => exact second
  | cons h _ ih => exact .cons h (ih second)

theorem tail {c : EntryContext} (entry : Entry c) {s : RAMMachine}
    (ready : Ready c s 40) (kept : registersPreserved c.initial s) (mem : s.mem = c.initial.mem)
    (selected : Address) (source : s.regs.get? .x5 = some selected) :
    ∃ t, Retired c s [40,44,46] t ∧ finished c t selected := by
  let stored := storeThenAdvance s (addr c 44) c.physical selected
  let status := setThenAdvance stored (addr c 46) .x10 0
  let done := redirect status (addr c 48) c.target
  have output := (kept .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans entry.outputReg
  have store := store_at entry ready output selected source
  have at44 : Ready c stored 44 := next_store entry ready selected
  have zero := immediate_44 entry at44
  have at46 : Ready c status 46 := next_write at44 .x10 0 (by simp [ScratchRegister])
  have link : status.regs.get? .x1 = some c.target := by
    have same := (kept .x1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans entry.link
    simpa (config := {decide := true}) only [status, stored, setThenAdvance, storeThenAdvance,
      read_put_other, registers_patchWord] using same
  have ret := return_at entry at46 link
  refine ⟨done, .cons store (.cons zero (.cons ret (.nil done))), ?_⟩
  constructor
  · exact memory_patchWord_congr (put s .nextPC (addr c 44)) c.initial c.physical selected mem
  constructor
  · simp (config := {decide := true}) only [done, status, redirect, setThenAdvance, read_put_other, read_put]
  constructor
  · exact read_put _ _ _
  · intro reg pc next statusReg data constant
    simp only [done, status, stored, redirect, setThenAdvance, storeThenAdvance]
    rw [read_put_other _ _ _ _ pc, read_put_other _ _ _ _ next, read_put_other _ _ _ _ next,
      read_put_other _ _ _ _ pc, read_put_other _ _ _ _ statusReg, read_put_other _ _ _ _ next,
      read_put_other _ _ _ _ pc, registers_patchWord, read_put_other _ _ _ _ next]
    exact kept reg pc next statusReg data constant

def expectedOffsets (c : EntryContext) : List Nat :=
  if fuel c = 8 then [0,4,8,30,32,40,44,46]
  else if fuel c = 10 then [0,4,8,12,14,34,36,40,44,46]
  else if fuel c = 11 then [0,4,8,12,14,18,22,38,40,44,46]
  else [0,4,8,12,14,18,22,26,28,40,44,46]

private theorem path_one (c : EntryContext) (entry : Entry c)
    (h1 : (value c).toNat < 64) :
    ∃ t, Retired c c.initial (expectedOffsets c) t ∧ finished c t 1 := by
  let s1 := setThenAdvance c.initial (addr c 4) .x5 (value c)
  have step0 : At c.initial c 0 s1 := load_at_entry c entry
  have ready0 : Ready c c.initial 0 := ⟨frame_refl _ _, by simpa [addr] using entry.pc⟩
  have ready1 : Ready c s1 4 := next_write ready0 .x5 (value c) (by simp [ScratchRegister])
  let s2 := setThenAdvance s1 (addr c 8) .x6 64
  have step1 : At s1 c 4 s2 := immediate_4 entry ready1
  have ready2 : Ready c s2 8 := next_write ready1 .x6 64 (by simp [ScratchRegister])
  let s3 := redirect s2 (addr c 12) (addr c 30)
  have comparison2 : (value c).toNat < (64 : Address).toNat := h1
  have step2 : At s2 c 8 s3 := by
    have left : s2.regs.get? .x5 = some (value c) := by
      simp (config := {decide := true}) only [s2, s1, setThenAdvance, read_put_other, read_put]
    have right : s2.regs.get? .x6 = some (64 : Address) := by
      simp (config := {decide := true}) only [s2, s1, setThenAdvance, read_put_other, read_put]
    simpa only [s3, comparison2, if_true] using compare_8 entry ready2 _ _ left right
  have ready3 : Ready c s3 30 := next_redirect ready2
  let s4 := setThenAdvance s3 (addr c 32) .x5 1
  have step3 : At s3 c 30 s4 := immediate_30 entry ready3
  have ready4 : Ready c s4 32 := next_write ready3 .x5 1 (by simp [ScratchRegister])
  let s5 := redirect s4 (addr c 34) (addr c 40)
  have step4 : At s4 c 32 s5 := jump_32 entry ready4
  have ready5 : Ready c s5 40 := next_redirect ready4
  have frame : registersPreserved c.initial s5 := by
    intro reg pc next status data constant
    simp only [s5, s4, s3, s2, s1, setThenAdvance, redirect]
    repeat first
      | rw [read_put_other _ _ _ _ pc]
      | rw [read_put_other _ _ _ _ next]
      | rw [read_put_other _ _ _ _ data]
      | rw [read_put_other _ _ _ _ constant]
  have source : s5.regs.get? .x5 = some (1 : Address) := by
    simp (config := {decide := true}) only [s5, s4, s3, s2, s1, setThenAdvance, redirect, read_put_other, read_put]
  have stem : Retired c c.initial [0,4,8,30,32] s5 :=
    .cons step0 (.cons step1 (.cons step2 (.cons step3 (.cons step4 (.nil s5)))))
  obtain ⟨t, suffix, done⟩ := tail entry ready5 frame rfl 1 source
  refine ⟨t, ?_, done⟩
  have retired := prefix_append stem suffix
  simpa [expectedOffsets, fuel, h1] using retired

private theorem path_two (c : EntryContext) (entry : Entry c)
    (h1 : ¬ (value c).toNat < 64)
    (h2 : (value c).toNat < 16384) :
    ∃ t, Retired c c.initial (expectedOffsets c) t ∧ finished c t 2 := by
  let s1 := setThenAdvance c.initial (addr c 4) .x5 (value c)
  have step0 : At c.initial c 0 s1 := load_at_entry c entry
  have ready0 : Ready c c.initial 0 := ⟨frame_refl _ _, by simpa [addr] using entry.pc⟩
  have ready1 : Ready c s1 4 := next_write ready0 .x5 (value c) (by simp [ScratchRegister])
  let s2 := setThenAdvance s1 (addr c 8) .x6 64
  have step1 : At s1 c 4 s2 := immediate_4 entry ready1
  have ready2 : Ready c s2 8 := next_write ready1 .x6 64 (by simp [ScratchRegister])
  let s3 := advance s2 (addr c 12)
  have comparison2 : ¬ (value c).toNat < (64 : Address).toNat := h1
  have step2 : At s2 c 8 s3 := by
    have left : s2.regs.get? .x5 = some (value c) := by
      simp (config := {decide := true}) only [s2, s1, setThenAdvance, read_put_other, read_put]
    have right : s2.regs.get? .x6 = some (64 : Address) := by
      simp (config := {decide := true}) only [s2, s1, setThenAdvance, read_put_other, read_put]
    simpa only [s3, comparison2, if_false] using compare_8 entry ready2 _ _ left right
  have ready3 : Ready c s3 12 := next_advance ready2
  let s4 := setThenAdvance s3 (addr c 14) .x6 16384
  have step3 : At s3 c 12 s4 := immediate_12 entry ready3
  have ready4 : Ready c s4 14 := next_write ready3 .x6 16384 (by simp [ScratchRegister])
  let s5 := redirect s4 (addr c 18) (addr c 34)
  have comparison4 : (value c).toNat < (16384 : Address).toNat := h2
  have step4 : At s4 c 14 s5 := by
    have left : s4.regs.get? .x5 = some (value c) := by
      simp (config := {decide := true}) only [s4, s3, s2, s1, setThenAdvance, advance, read_put_other, read_put]
    have right : s4.regs.get? .x6 = some (16384 : Address) := by
      simp (config := {decide := true}) only [s4, s3, s2, s1, setThenAdvance, read_put_other, read_put]
    simpa only [s5, comparison4, if_true] using compare_14 entry ready4 _ _ left right
  have ready5 : Ready c s5 34 := next_redirect ready4
  let s6 := setThenAdvance s5 (addr c 36) .x5 2
  have step5 : At s5 c 34 s6 := immediate_34 entry ready5
  have ready6 : Ready c s6 36 := next_write ready5 .x5 2 (by simp [ScratchRegister])
  let s7 := redirect s6 (addr c 38) (addr c 40)
  have step6 : At s6 c 36 s7 := jump_36 entry ready6
  have ready7 : Ready c s7 40 := next_redirect ready6
  have frame : registersPreserved c.initial s7 := by
    intro reg pc next status data constant
    simp only [s7, s6, s5, s4, s3, s2, s1, setThenAdvance, advance, redirect]
    repeat first
      | rw [read_put_other _ _ _ _ pc]
      | rw [read_put_other _ _ _ _ next]
      | rw [read_put_other _ _ _ _ data]
      | rw [read_put_other _ _ _ _ constant]
  have source : s7.regs.get? .x5 = some (2 : Address) := by
    simp (config := {decide := true}) only [s7, s6, s5, s4, s3, s2, s1, setThenAdvance, advance, redirect, read_put_other, read_put]
  have stem : Retired c c.initial [0,4,8,12,14,34,36] s7 :=
    .cons step0 (.cons step1 (.cons step2 (.cons step3 (.cons step4 (.cons step5 (.cons step6 (.nil s7)))))))
  obtain ⟨t, suffix, done⟩ := tail entry ready7 frame rfl 2 source
  refine ⟨t, ?_, done⟩
  have retired := prefix_append stem suffix
  simpa [expectedOffsets, fuel, h1, h2] using retired

private theorem path_four (c : EntryContext) (entry : Entry c)
    (h1 : ¬ (value c).toNat < 64)
    (h2 : ¬ (value c).toNat < 16384)
    (h3 : (value c).toNat < 1073741824) :
    ∃ t, Retired c c.initial (expectedOffsets c) t ∧ finished c t 4 := by
  let s1 := setThenAdvance c.initial (addr c 4) .x5 (value c)
  have step0 : At c.initial c 0 s1 := load_at_entry c entry
  have ready0 : Ready c c.initial 0 := ⟨frame_refl _ _, by simpa [addr] using entry.pc⟩
  have ready1 : Ready c s1 4 := next_write ready0 .x5 (value c) (by simp [ScratchRegister])
  let s2 := setThenAdvance s1 (addr c 8) .x6 64
  have step1 : At s1 c 4 s2 := immediate_4 entry ready1
  have ready2 : Ready c s2 8 := next_write ready1 .x6 64 (by simp [ScratchRegister])
  let s3 := advance s2 (addr c 12)
  have comparison2 : ¬ (value c).toNat < (64 : Address).toNat := h1
  have step2 : At s2 c 8 s3 := by
    have left : s2.regs.get? .x5 = some (value c) := by
      simp (config := {decide := true}) only [s2, s1, setThenAdvance, read_put_other, read_put]
    have right : s2.regs.get? .x6 = some (64 : Address) := by
      simp (config := {decide := true}) only [s2, s1, setThenAdvance, read_put_other, read_put]
    simpa only [s3, comparison2, if_false] using compare_8 entry ready2 _ _ left right
  have ready3 : Ready c s3 12 := next_advance ready2
  let s4 := setThenAdvance s3 (addr c 14) .x6 16384
  have step3 : At s3 c 12 s4 := immediate_12 entry ready3
  have ready4 : Ready c s4 14 := next_write ready3 .x6 16384 (by simp [ScratchRegister])
  let s5 := advance s4 (addr c 18)
  have comparison4 : ¬ (value c).toNat < (16384 : Address).toNat := h2
  have step4 : At s4 c 14 s5 := by
    have left : s4.regs.get? .x5 = some (value c) := by
      simp (config := {decide := true}) only [s4, s3, s2, s1, setThenAdvance, advance, read_put_other, read_put]
    have right : s4.regs.get? .x6 = some (16384 : Address) := by
      simp (config := {decide := true}) only [s4, s3, s2, s1, setThenAdvance, read_put_other, read_put]
    simpa only [s5, comparison4, if_false] using compare_14 entry ready4 _ _ left right
  have ready5 : Ready c s5 18 := next_advance ready4
  let s6 := setThenAdvance s5 (addr c 22) .x6 1073741824
  have step5 : At s5 c 18 s6 := immediate_18 entry ready5
  have ready6 : Ready c s6 22 := next_write ready5 .x6 1073741824 (by simp [ScratchRegister])
  let s7 := redirect s6 (addr c 26) (addr c 38)
  have comparison6 : (value c).toNat < (1073741824 : Address).toNat := h3
  have step6 : At s6 c 22 s7 := by
    have left : s6.regs.get? .x5 = some (value c) := by
      simp (config := {decide := true}) only [s6, s5, s4, s3, s2, s1, setThenAdvance, advance, read_put_other, read_put]
    have right : s6.regs.get? .x6 = some (1073741824 : Address) := by
      simp (config := {decide := true}) only [s6, s5, s4, s3, s2, s1, setThenAdvance, read_put_other, read_put]
    simpa only [s7, comparison6, if_true] using compare_22 entry ready6 _ _ left right
  have ready7 : Ready c s7 38 := next_redirect ready6
  let s8 := setThenAdvance s7 (addr c 40) .x5 4
  have step7 : At s7 c 38 s8 := immediate_38 entry ready7
  have ready8 : Ready c s8 40 := next_write ready7 .x5 4 (by simp [ScratchRegister])
  have frame : registersPreserved c.initial s8 := by
    intro reg pc next status data constant
    simp only [s8, s7, s6, s5, s4, s3, s2, s1, setThenAdvance, advance, redirect]
    repeat first
      | rw [read_put_other _ _ _ _ pc]
      | rw [read_put_other _ _ _ _ next]
      | rw [read_put_other _ _ _ _ data]
      | rw [read_put_other _ _ _ _ constant]
  have source : s8.regs.get? .x5 = some (4 : Address) := by
    simp (config := {decide := true}) only [s8, s7, s6, s5, s4, s3, s2, s1, setThenAdvance, advance, redirect, read_put_other, read_put]
  have stem : Retired c c.initial [0,4,8,12,14,18,22,38] s8 :=
    .cons step0 (.cons step1 (.cons step2 (.cons step3 (.cons step4 (.cons step5 (.cons step6 (.cons step7 (.nil s8))))))))
  obtain ⟨t, suffix, done⟩ := tail entry ready8 frame rfl 4 source
  refine ⟨t, ?_, done⟩
  have retired := prefix_append stem suffix
  simpa [expectedOffsets, fuel, h1, h2, h3] using retired

private theorem path_eight (c : EntryContext) (entry : Entry c)
    (h1 : ¬ (value c).toNat < 64)
    (h2 : ¬ (value c).toNat < 16384)
    (h3 : ¬ (value c).toNat < 1073741824) :
    ∃ t, Retired c c.initial (expectedOffsets c) t ∧ finished c t 8 := by
  let s1 := setThenAdvance c.initial (addr c 4) .x5 (value c)
  have step0 : At c.initial c 0 s1 := load_at_entry c entry
  have ready0 : Ready c c.initial 0 := ⟨frame_refl _ _, by simpa [addr] using entry.pc⟩
  have ready1 : Ready c s1 4 := next_write ready0 .x5 (value c) (by simp [ScratchRegister])
  let s2 := setThenAdvance s1 (addr c 8) .x6 64
  have step1 : At s1 c 4 s2 := immediate_4 entry ready1
  have ready2 : Ready c s2 8 := next_write ready1 .x6 64 (by simp [ScratchRegister])
  let s3 := advance s2 (addr c 12)
  have comparison2 : ¬ (value c).toNat < (64 : Address).toNat := h1
  have step2 : At s2 c 8 s3 := by
    have left : s2.regs.get? .x5 = some (value c) := by
      simp (config := {decide := true}) only [s2, s1, setThenAdvance, read_put_other, read_put]
    have right : s2.regs.get? .x6 = some (64 : Address) := by
      simp (config := {decide := true}) only [s2, s1, setThenAdvance, read_put_other, read_put]
    simpa only [s3, comparison2, if_false] using compare_8 entry ready2 _ _ left right
  have ready3 : Ready c s3 12 := next_advance ready2
  let s4 := setThenAdvance s3 (addr c 14) .x6 16384
  have step3 : At s3 c 12 s4 := immediate_12 entry ready3
  have ready4 : Ready c s4 14 := next_write ready3 .x6 16384 (by simp [ScratchRegister])
  let s5 := advance s4 (addr c 18)
  have comparison4 : ¬ (value c).toNat < (16384 : Address).toNat := h2
  have step4 : At s4 c 14 s5 := by
    have left : s4.regs.get? .x5 = some (value c) := by
      simp (config := {decide := true}) only [s4, s3, s2, s1, setThenAdvance, advance, read_put_other, read_put]
    have right : s4.regs.get? .x6 = some (16384 : Address) := by
      simp (config := {decide := true}) only [s4, s3, s2, s1, setThenAdvance, read_put_other, read_put]
    simpa only [s5, comparison4, if_false] using compare_14 entry ready4 _ _ left right
  have ready5 : Ready c s5 18 := next_advance ready4
  let s6 := setThenAdvance s5 (addr c 22) .x6 1073741824
  have step5 : At s5 c 18 s6 := immediate_18 entry ready5
  have ready6 : Ready c s6 22 := next_write ready5 .x6 1073741824 (by simp [ScratchRegister])
  let s7 := advance s6 (addr c 26)
  have comparison6 : ¬ (value c).toNat < (1073741824 : Address).toNat := h3
  have step6 : At s6 c 22 s7 := by
    have left : s6.regs.get? .x5 = some (value c) := by
      simp (config := {decide := true}) only [s6, s5, s4, s3, s2, s1, setThenAdvance, advance, read_put_other, read_put]
    have right : s6.regs.get? .x6 = some (1073741824 : Address) := by
      simp (config := {decide := true}) only [s6, s5, s4, s3, s2, s1, setThenAdvance, read_put_other, read_put]
    simpa only [s7, comparison6, if_false] using compare_22 entry ready6 _ _ left right
  have ready7 : Ready c s7 26 := next_advance ready6
  let s8 := setThenAdvance s7 (addr c 28) .x5 8
  have step7 : At s7 c 26 s8 := immediate_26 entry ready7
  have ready8 : Ready c s8 28 := next_write ready7 .x5 8 (by simp [ScratchRegister])
  let s9 := redirect s8 (addr c 30) (addr c 40)
  have step8 : At s8 c 28 s9 := jump_28 entry ready8
  have ready9 : Ready c s9 40 := next_redirect ready8
  have frame : registersPreserved c.initial s9 := by
    intro reg pc next status data constant
    simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, setThenAdvance, advance, redirect]
    repeat first
      | rw [read_put_other _ _ _ _ pc]
      | rw [read_put_other _ _ _ _ next]
      | rw [read_put_other _ _ _ _ data]
      | rw [read_put_other _ _ _ _ constant]
  have source : s9.regs.get? .x5 = some (8 : Address) := by
    simp (config := {decide := true}) only [s9, s8, s7, s6, s5, s4, s3, s2, s1, setThenAdvance, advance, redirect, read_put_other, read_put]
  have stem : Retired c c.initial [0,4,8,12,14,18,22,26,28] s9 :=
    .cons step0 (.cons step1 (.cons step2 (.cons step3 (.cons step4 (.cons step5 (.cons step6 (.cons step7 (.cons step8 (.nil s9)))))))))
  obtain ⟨t, suffix, done⟩ := tail entry ready9 frame rfl 8 source
  refine ⟨t, ?_, done⟩
  have retired := prefix_append stem suffix
  simpa [expectedOffsets, fuel, h1, h2, h3] using retired

theorem expected_length (c : EntryContext) : (expectedOffsets c).length = fuel c := by
  by_cases h1 : (value c).toNat < 64
  · simp [expectedOffsets, fuel, h1]
  · by_cases h2 : (value c).toNat < 16384
    · simp [expectedOffsets, fuel, h1, h2]
    · by_cases h3 : (value c).toNat < 1073741824 <;> simp [expectedOffsets, fuel, h1, h2, h3]

theorem execution (c : EntryContext) (entry : Entry c) :
    ∃ t, final c = .ok (some ((expectedOffsets c).map (addr c))) t ∧
      finished c t (BitVec.ofNat 64 (width (UInt64.ofBitVec (value c)) entry.valueBound)) := by
  have all : ∃ t, Retired c c.initial (expectedOffsets c) t ∧
      finished c t (BitVec.ofNat 64 (width (UInt64.ofBitVec (value c)) entry.valueBound)) := by
    by_cases h1 : (value c).toNat < 64
    · simpa [width_cases, h1] using path_one c entry h1
    · by_cases h2 : (value c).toNat < 16384
      · simpa [width_cases, h1, h2] using path_two c entry h1 h2
      · by_cases h3 : (value c).toNat < 1073741824
        · simpa [width_cases, h1, h2, h3] using path_four c entry h1 h2 h3
        · simpa [width_cases, h1, h2, h3] using path_eight c entry h1 h2 h3
  obtain ⟨t, retired, effect⟩ := all
  exact ⟨t, by simpa only [final, expected_length] using run_retired retired, effect⟩

theorem termination : TerminationGuarantee := by
  intro c entry
  obtain ⟨t, replay, _⟩ := execution c entry
  exact ⟨t, _, replay, by simp [expected_length]⟩

theorem reference : ReferenceGuarantee := by
  intro c entry t pcs complete
  obtain ⟨actual, replay, effect⟩ := execution c entry
  have same : actual = t := (EStateM.Result.ok.inj (replay.symm.trans complete)).2
  subst t
  exact effect.1

theorem frame : FrameGuarantee := by
  intro c entry t pcs complete index outside
  rw [reference c entry t pcs complete]
  exact patchWord_outside _ _ _ _ outside

theorem calling_convention : CallGuarantee := by
  intro c entry t pcs complete
  obtain ⟨actual, replay, effect⟩ := execution c entry
  have same : actual = t := (EStateM.Result.ok.inj (replay.symm.trans complete)).2
  subst t
  exact effect.2

theorem public_trace : PublicTrace := by
  intro a b entryA entryB equiv
  obtain ⟨_, replayA, _⟩ := execution a entryA
  obtain ⟨_, replayB, _⟩ := execution b entryB
  obtain ⟨bases, inputs, outputs, fuels⟩ := equiv
  have addresses : addr a = addr b := by
    funext i
    change a.base + BitVec.ofNat 64 i = b.base + BitVec.ofNat 64 i
    rw [bases]
  simp only [observations, replayA, replayB, expectedOffsets, addresses, inputs, outputs, fuels]

theorem equal : EqualExpected := by
  constructor <;> first
    | exact reference
    | exact frame
    | exact calling_convention
    | exact termination
    | exact public_trace

#print axioms equal

end Quic.Vlen.RISCV64
