import Proofs.QuicCvPutRISCV64Steps
import Proofs.RISCV64WordRAM
import Proofs.QuicCvPutCopy

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.CvPut.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

abbrev r : BitVec 5 → regidx := .Regidx

inductive Executes : List Access → RAMMachine → RAMMachine → Prop where
  | stop (s : RAMMachine) : Executes [] s s
  | next {events : List Access} {s t u : RAMMachine} {e : Access}
      (atPC : s.regs.get? .PC = some e.pc)
      (step : fetchedStep.run s = .ok (some e) t)
      (tail : Executes events t u) :
      Executes (e :: events) s u


abbrev address := atOffset

def event (base : Address) (i : Nat) : Access :=
  ⟨address base i, 4, none, none⟩

def readAt (base : Address) (i : Nat) (a : Address) (w : Nat) : Access :=
  {event base i with read := some (a,w)}

def writeAt (base : Address) (i : Nat) (a : Address) (w : Nat) : Access :=
  {event base i with write := some (a,w)}

def setPCs (s : RAMMachine) (pc : Address) : RAMMachine :=
  put (put s .nextPC pc) .PC pc

def advance (s : RAMMachine) (reg : Register) (w : RegisterType reg) (pc : Address) : RAMMachine :=
  put (put (put s .nextPC pc) reg w) .PC pc

theorem Executes.append {a b s t u} (left : Executes a s t) (right : Executes b t u) :
    Executes (a ++ b) s u := by
  induction left with
  | stop => exact right
  | next pc run _ ih => exact .next pc run (ih right)

theorem overwriteNext (s : RAMMachine) (old a : Address) :
    put (put s .nextPC old) .nextPC a = put s .nextPC a := by
  simp [put]
  apply Std.ExtDHashMap.ext_get?
  intro reg
  by_cases h : Register.nextPC = reg <;> simp [h, Std.ExtDHashMap.get?_insert]


theorem stepFinish {s t : RAMMachine} {pc next : Address}
    {ins : instruction} {access : Access} (atPC : s.regs.get? .PC = some pc)
    (decoded : fetchDecode.run s = .ok (some ins) s)
    (seen : (observe ins).run s = .ok access s)
    (effect : (execute ins).run (put s .nextPC (pc + BitVec.ofNat 64 4)) =
      .ok (.Retire_Success ()) t)
    (atNext : t.regs.get? .nextPC = some next) :
    fetchedStep.run s = .ok (some access) (put t .PC next) := by
  simp only [fetchedStep, run_bind, decoded, seen, retire_decoded execute 4 ins pc next atPC effect atNext,
    ↓reduceIte, run_pure]

theorem alignedSite {l s} (h : Loaded l s) (offset : Nat) (inside : offset ∈ offsets) :
    Sail.BitVec.access (address l.actualEntry offset) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  simp only [offsets,List.mem_map,List.mem_range] at inside
  obtain ⟨i,hi,rfl⟩ := inside
  have k := h.entryAligned
  simp [address, atOffset, BitVec.toNat_add]
  omega

theorem decodedSite {l s} (h : Loaded l s) {t : RAMMachine}
    (frame : ProtectedFrame s.footprint s.machine t) {offset : Nat}
    (inside : offset ∈ offsets) (atPC : t.regs.get? .PC = some (address l.actualEntry offset)) :
    fetchDecode.run t = .ok (some (inst offset)) t := by
  have image := h.fetchGrant t frame offset inside
  have compressed := zca_of_frame frame h.misa
  have landing := landing_disabled_of_frame frame h.misa h.senvcfg h.menvcfg h.user
  have fetched := fetch_from_mapping _ (halfword offset) (halfword (offset + 2))
    atPC (alignedSite h _ inside) compressed ⟨image.word, image.low, image.upper⟩
  have decoded := decode_image t offset inside compressed landing
  have full : isRVC (halfword offset) = false := by
    simp only [sites_literal, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  unfold fetchDecode
  simp [run_bind, fetched, full]
  change (some <$> encdec_backwards (halfword (offset+2) ++ halfword offset)).run t = _
  rw [run_map, decoded]

theorem frameAdvance (footprint : Nat → Prop) (s : RAMMachine) (reg : Register)
    (value : RegisterType reg) (pc : Address) (scratch : ScratchRegister reg) :
    ProtectedFrame footprint s (advance s reg value pc) :=
  frame_three_registers footprint s .nextPC pc (by simp [ScratchRegister]) reg value scratch
    .PC pc (by simp [ScratchRegister])

theorem frameSetPCs (footprint : Nat → Prop) (s : RAMMachine) (pc : Address) :
    ProtectedFrame footprint s (setPCs s pc) :=
  frame_trans (frame_put footprint s .nextPC pc (by simp [ScratchRegister]))
    (frame_put footprint _ .PC pc (by simp [ScratchRegister]))

theorem stagesRead {l s} (h : Loaded l s) {t : RAMMachine}
    (frame : ProtectedFrame s.footprint s.machine t) :
    (∃ m : Address, t.regs.get? .mstatus = some m ∧ _get_Mstatus_MPRV m = 0#1) ∧
    t.regs.get? .cur_privilege = some .User ∧
    (∃ m, (LeanRV64D.Functions.translationMode .User).run t = .ok m t) := by
  obtain ⟨bits, atBits, clear⟩ := h.mstatus
  obtain ⟨mode, atMode⟩ := h.mode t frame.1
  exact ⟨⟨bits, ((frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atBits), clear⟩,
    ((frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans h.user),
    ⟨mode, atMode⟩⟩
theorem nextAddress (b : Address) (i j : Nat) :
    address b i + BitVec.ofNat 64 j = address b (i + j) := by
  simp [address, atOffset, BitVec.ofNat_add, BitVec.add_assoc]

theorem atAdvance (t : RAMMachine) (r : Register) (v : RegisterType r) (a : Address) :
    (advance t r v a).regs.get? .PC = some a := read_put _ _ _

theorem atSetPCs (t : RAMMachine) (a : Address) :
    (setPCs t a).regs.get? .PC = some a := read_put _ _ _

theorem inStage (s : RAMMachine) (pc : Address) (r : Register) (v : RegisterType r)
    (neq : r ≠ Register.nextPC) (read : s.regs.get? r = some v) :
    (put s .nextPC pc).regs.get? r = some v :=
  (read_put_other _ _ _ _ neq).trans read

theorem ordinaryStep {l s} (h : Loaded l s) {t after : RAMMachine}
    {i : Nat} {ins : instruction} {next : Address}
    (fr : ProtectedFrame s.footprint s.machine t) (site : i ∈ offsets)
    (pc : t.regs.get? .PC = some (address l.actualEntry i))
    (encoding : inst i = ins)
    (observation : (observe ins).run t = .ok (event l.actualEntry i) t)
    (effect : (execute ins).run (put t .nextPC (address l.actualEntry i + BitVec.ofNat 64 4)) =
      .ok (.Retire_Success ()) after)
    (nextPC : after.regs.get? .nextPC = some next) :
    fetchedStep.run t = .ok (some (event l.actualEntry i)) (put after .PC next) := by
  apply stepFinish pc _ observation effect nextPC
  rw [decodedSite h fr site pc, encoding]

end Quic.CvPut.RISCV64
