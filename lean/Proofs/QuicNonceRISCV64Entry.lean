import Requirements.QuicNonceRISCV64
import Proofs.QuicNonceRISCV64Effects

noncomputable section
namespace Quic.Nonce.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

abbrev footprint (c : Context) := ProtectedFrame c.footprint c.p.entry
def pcAt (c : Context) (off : Nat) := c.p.pc + BitVec.ofNat 64 off

theorem fetchAt (c : Context) {s : RAMMachine} (i : Nat) (hi : i ∈ offsets)
    (frame : footprint c s) (pc : s.regs.get? .PC = some (pcAt c i)) :
    (fetch ()).run s = .ok (if isRVC (halfword i) then .F_RVC (halfword i)
      else .F_Base (highHalf c.mapping c.p.pc i ++ halfword i)) s := by
  obtain ⟨word, low, upper⟩ := c.codeScope i hi
  exact fetch_from_initial_frame c.platform frame _ _ _ word low upper
    (c.code i hi) c.misa pc (c.codeAligned i hi)

theorem noLanding (c : Context) {s : RAMMachine} (frame : footprint c s) :
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s :=
  landing_disabled_of_frame frame c.misa c.supervisor c.machine c.privilege

theorem compressedEnabled (c : Context) {s : RAMMachine} (frame : footprint c s) :
    (currentlyEnabled .Ext_Zca).run s = .ok true s :=
  zca_of_frame frame c.misa

def staging (c : Context) (s : RAMMachine) (offset width : Nat) :=
  put s .nextPC (pcAt c offset + BitVec.ofNat 64 width)

theorem stageFrame (c : Context) {s : RAMMachine} (frame : footprint c s) (offset width : Nat) :
    footprint c (staging c s offset width) :=
  frame_trans frame (frame_put _ _ _ _ (by simp [ScratchRegister]))

theorem retireCompressed (c : Context) {s t : RAMMachine} (offset : Nat) (hi : offset ∈ offsets)
    (word : BitVec 16) (inst : instruction) (next : Address)
    (present : halfword offset = word) (rvc : isRVC word = true)
    (frame : footprint c s) (atPC : s.regs.get? .PC = some (pcAt c offset))
    (decoded : (encdec_compressed_backwards word).run s = .ok inst s)
    (effect : (executeSite inst).run (staging c s offset 2) = .ok (.Retire_Success ()) t)
    (atNext : t.regs.get? .nextPC = some next) :
    (retireFetched executeSite).run s = .ok true (put t .PC next) := by
  have fetched := fetchAt c offset hi frame atPC
  simp only [present, rvc, if_true] at fetched
  exact retire_compressed executeSite word inst _ _ atPC fetched decoded effect atNext

theorem retireBase (c : Context) {s t : RAMMachine} (offset : Nat) (hi : offset ∈ offsets)
    (word : BitVec 32) (inst : instruction) (next : Address)
    (present : BitVec.append (highHalf c.mapping c.p.pc offset) (halfword offset) = word)
    (rvc : isRVC (halfword offset) = false)
    (frame : footprint c s) (atPC : s.regs.get? .PC = some (pcAt c offset))
    (decoded : (encdec_backwards word).run s = .ok inst s)
    (effect : (executeSite inst).run (staging c s offset 4) = .ok (.Retire_Success ()) t)
    (atNext : t.regs.get? .nextPC = some next) :
    (retireFetched executeSite).run s = .ok true (put t .PC next) := by
  have fetched := fetchAt c offset hi frame atPC
  simp only [rvc, Bool.false_eq_true, if_false] at fetched
  change (fetch ()).run s = .ok (.F_Base (BitVec.append (highHalf c.mapping c.p.pc offset) (halfword offset))) s at fetched
  rw [present] at fetched
  exact retire_base executeSite word inst _ _ atPC fetched decoded effect atNext

theorem inputReadFacts (c : Context) {s : RAMMachine} (frame : footprint c s)
    (address : Address) (width : Nat) (site : inputSite c.p address width) :
    OrdinaryRead c.mapping s address width (.Load .Data) ∧
    (transform_effective_address (.Virtaddr address) (.Load .Data)).run s = .ok (.Virtaddr address) s :=
  ⟨c.platform.transport _ _ _ _ _ frame.1 frame.2 (c.inputScope _ _ site) (c.inputRead _ _ site),
   c.platform.transformLoad _ _ _ frame.1 (c.inputAddress _ _ site)⟩

theorem dataControl (c : Context) {s : RAMMachine} (frame : footprint c s) :
    ∃ status mode, s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      s.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run s = .ok mode s := by
  obtain ⟨status, hs, hp⟩ := c.mstatus
  obtain ⟨mode, hm⟩ := c.mode
  refine ⟨status, mode, ?_, hp, ?_, c.platform.userMode _ _ _ frame.1 hm⟩
  · rw [← frame.1 .mstatus (by simp [ScratchRegister]), hs]
  · rw [← frame.1 .cur_privilege (by simp [ScratchRegister]), c.privilege]

def advance (s : RAMMachine) (next : Address) (r : Register) (value : RegisterType r) :=
  put (put (put s .nextPC next) r value) .PC next

theorem frameAdvance (c : Context) {s : RAMMachine} (frame : footprint c s)
    (next : Address) (reg : Register) (val : RegisterType reg) (scratch : ScratchRegister reg) :
    footprint c (advance s next reg val) := by
  unfold advance
  refine frame_trans frame ?_
  apply frame_three_registers <;> first | exact scratch | simp [ScratchRegister]

end Quic.Nonce.RISCV64
