import Expected.QuicDerSigPutARM64Baseline
import Proofs.QuicDerIntPutARM64

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace Quic.DerSigPut.ARM64
open Arm64
open Quic.Baseline (Address)
open Quic.DerIntPut (Access address)

def instructions : List Instr :=
  [.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-64)),
   .addSubImm .W64 .ADD (.gpr 29) .sp 0 false,
   .stp .W64 .x0 .x1 (.Offset .sp 16),
   .str .X64 .x2 (.Offset .sp 32),
   .addSubImm .W64 .ADD .x1 .x1 2 false,
   .addSubImm .W64 .ADD .x2 .sp 40 false,
   .bl (-152),
   .ldr .W64 .X64 false .x0 (.Offset .sp 16),
   .addSubImm .W64 .ADD .x0 .x0 32 false,
   .ldr .W64 .X64 false .x1 (.Offset .sp 24),
   .ldr .W64 .X64 false .x3 (.Offset .sp 40),
   .addSubImm .W64 .ADD .x1 .x1 2 false,
   .addSubShift .W64 .ADD .x1 .x1 .x3 .LSL 0,
   .addSubImm .W64 .ADD .x2 .sp 48 false,
   .bl (-184),
   .ldr .W64 .X64 false .x0 (.Offset .sp 40),
   .ldr .W64 .X64 false .x3 (.Offset .sp 48),
   .addSubShift .W64 .ADD .x0 .x0 .x3 .LSL 0,
   .ldr .W64 .X64 false .x1 (.Offset .sp 24),
   .moveWide .W32 .MOVZ .x3 0x30 0,
   .str .B8 .x3 (.Offset .x1 0),
   .str .B8 .x0 (.Offset .x1 1),
   .addSubImm .W64 .ADD .x0 .x0 2 false,
   .ldr .W64 .X64 false .x2 (.Offset .sp 32),
   .str .X64 .x0 (.Offset .x2 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 64),
   .ret .lr]

theorem decodeImage : words.map decode = instructions.map some := by decide +kernel

theorem fetchSame (base integer : Address) (s : State) :
    (program base).fetchMem s.mem s.pc =
      (Quic.DerIntPut.ARM64.program integer).fetchMem s.mem s.pc := by
  rfl

theorem evalSame (base integer : Address) (i : Instr) (s : State) :
    eval base integer false i s = (Quic.DerIntPut.ARM64.program integer).evalInst i s := by
  rfl

theorem fetchImage {base integer : Address} {s : State} (image : HasImage base s.mem)
    (i : Fin words.length) (pc : s.pc = address base (4 * i.val)) :
    fetch base integer s = some (false, instructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := image i
  have decodes : decode words[i.val] = some (instructions[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) decodeImage
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
    exact Option.some.inj atSite
  have loaded : (program base).fetchMem s.mem s.pc =
      some (instructions[i.val]'(by exact i.isLt)) := by
    rw [pc]
    unfold Program.fetchMem
    change (if false then none else if _ then none else if !_ then none else _) = _
    simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes]
    rfl
  simp [fetch, loaded]

theorem append {base integer es fs s u t}
    (a : Executes base integer es s u) (b : Executes base integer fs u t) :
    Executes base integer (es ++ fs) s t := by
  induction a with
  | stop => exact b
  | next live loaded _ ih => exact .next live loaded (ih b)

theorem observe_pc (inst : Instr) (s : State) : (observe inst s).pc = s.pc := by
  unfold observe
  split <;> try rfl
  unfold Quic.DerIntPut.ARM64.observe
  split <;> rfl

theorem unique {base integer es fs s t u target}
    (left : Executes base integer es s t) (right : Executes base integer fs s u)
    (returned : t.pc = target) (returned' : u.pc = target)
    (first : ∀ e ∈ es, e.pc ≠ target) (first' : ∀ e ∈ fs, e.pc ≠ target) :
    es = fs ∧ t = u := by
  induction left generalizing fs u with
  | stop =>
    cases right with
    | stop => exact ⟨rfl, rfl⟩
    | @next _ state _ _ instruction _ _ _ =>
      exfalso
      apply first' _ (List.mem_cons_self)
      simpa only [observe_pc] using returned
  | @next _ state _ _ instruction live loaded tail ih =>
    cases right with
    | stop => exact (first (observe instruction state) (by simp) ((observe_pc _ _).trans returned')).elim
    | next _ loaded' tail' =>
      injection Option.some.inj (loaded.symm.trans loaded') with hTag hInstr
      cases hTag
      cases hInstr
      obtain ⟨rfl, rfl⟩ := ih tail' returned returned' (fun e he => first e (by simp [he]))
        (fun e he => first' e (by simp [he]))
      exact ⟨rfl, rfl⟩

private def pairAccess (i : Option Instr) : Bool :=
  match i with
  | some (.stp .W64 _ _ _) | some (.ldp .W64 _ _ _ _) => true
  | _ => false

private theorem integerHasNoPair :
    ∀ j : Fin Quic.DerIntPut.ARM64.words.length,
      pairAccess (decode Quic.DerIntPut.ARM64.words[j.val]) = false := by decide +kernel

open Quic.DerIntPut.ARM64 in
theorem integerObservation {integer : Address} {s : State} {i : Instr}
    (loaded : (Quic.DerIntPut.ARM64.program integer).fetchMem s.mem s.pc = some i)
    (word : ∃ j : Fin Quic.DerIntPut.ARM64.words.length,
      s.mem.read32 s.pc = Quic.DerIntPut.ARM64.words[j.val]) :
    Quic.DerSigPut.ARM64.observe i s = Quic.DerIntPut.ARM64.observe i s := by
  obtain ⟨j, word⟩ := word
  unfold Program.fetchMem at loaded
  change (if false then none else if _ then none else if !_ then none else _) = _ at loaded
  simp only [Bool.false_eq_true, if_false] at loaded
  split at loaded <;> try contradiction
  split at loaded <;> try contradiction
  rw [word] at loaded
  have separate := integerHasNoPair j
  rw [loaded] at separate
  unfold Quic.DerSigPut.ARM64.observe
  split <;> simp_all [pairAccess]

end Quic.DerSigPut.ARM64
