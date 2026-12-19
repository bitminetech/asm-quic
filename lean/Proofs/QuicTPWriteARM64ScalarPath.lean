import Proofs.QuicTPWriteARM64Frozen

namespace Quic.TPWrite.ARM64.Frozen
open Arm64
open Quic.Baseline (Address)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.TPInt.ARM64

set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

def supported : Instr → Bool
  | .ldr .. | .ldp .. | .bl .. | .b .. | .cbz .. | .bCond .. | .ret ..
  | .moveWide .. | .addSubImm .. | .addSubShift .. | .logicalShift ..
  | .system true _ => true
  | .str w .. => match w with | .X64 | .B8 => true | _ => false
  | .stp w .. => match w with | .W64 => true | _ => false
  | _ => false

theorem allSupported : ∀ j : Fin words.length,
    ((Arm64.decode words[j.val]).map supported).getD false = true := by decide +kernel

theorem scalar {i : Instr} (ok : supported i = true) (s : State) (base : Address) :
    Kept s ((program base).evalInst i s) := by
  change Kept s (execInstWithSvc (evalSvc noSyscalls) i s)
  cases i <;> simp only [supported,Bool.false_eq_true] at ok
  case str w r a =>
    cases w <;> simp only [Bool.false_eq_true] at ok
    all_goals
      simp only [execInstWithSvc,execStr]
      split
      · exact ⟨rfl,MemoryFrame.refl _ _⟩
      split
      · exact ⟨rfl,MemoryFrame.refl _ _⟩
      rename_i allow
      simp at allow
      split <;> first | exact ⟨rfl,byte _ _ allow⟩ | exact ⟨rfl,word _ _ allow⟩
  case stp w r t a =>
    cases w <;> simp only [Bool.false_eq_true] at ok
    simp only [execInstWithSvc,execStp]
    split
    · exact ⟨rfl,MemoryFrame.refl _ _⟩
    split
    · exact ⟨rfl,MemoryFrame.refl _ _⟩
    rename_i allow
    simp at allow
    split <;> exact ⟨rfl,pair _ _ _ allow.1 allow.2⟩
  case system isHalt imm =>
    cases isHalt <;> simp only [supported,Bool.false_eq_true] at ok
    simp only [execInstWithSvc,if_true]
    split <;> exact ⟨rfl,MemoryFrame.refl _ _⟩
  all_goals
    simp only [execInstWithSvc,execLdr,execLdp,execMoveWide,execAddSubImm,execAddSubShift,execLogicalShift]
    repeat' first | exact ⟨rfl,MemoryFrame.refl _ _⟩ | split

variable {s t : State} {base : Address}

def Within (base : Address) (es : List Observation) :=
  ∀ e ∈ es, ∃ j : Fin words.length, e.pc = addr base j.val

theorem wrapper {es} (run : Fetched base s es t) (live : Within base es)
    (text : TPInt.ARM64.HasImage base s.mem) : Kept s t := by
  induction run with
  | done => exact .refl _
  | @next a b i trace running fetch _ ih =>
    obtain ⟨j,here⟩ := live _ List.mem_cons_self
    have pc : (observe a i).pc = a.pc := by unfold observe; dsimp; split <;> rfl
    rw [pc] at here
    rw [here,fetch_equal.2.1 _ _ _ text] at fetch
    have yes := allSupported j
    rw [fetch] at yes
    have one := scalar (i := i) yes a base
    exact one.trans (ih (fun e h => live e (List.mem_cons_of_mem _ h)) (one.image text))

end Quic.TPWrite.ARM64.Frozen
