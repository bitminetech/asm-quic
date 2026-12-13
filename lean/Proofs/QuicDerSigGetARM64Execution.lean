import Expected.QuicDerSigGetARM64Baseline

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace Quic.DerSigGet.ARM64
open Arm64
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address)

def ambient (s : State) : State :=
  {s with regs := default, sp := 0, pc := 0, pstate := default, mem := default}

def Stable (s t : State) : Prop :=
  ambient t = ambient s ∧
  ∀ i : BitVec 5, 18 ≤ i.toNat → i ≠ 29 → i ≠ 30 → t.regs.read i = s.regs.read i

theorem Stable.trans {s t u : State} (a : Stable s t) (b : Stable t u) : Stable s u :=
  ⟨b.1.trans a.1, fun i h fp lr => (b.2 i h fp lr).trans (a.2 i h fp lr)⟩

theorem Stable.abi {s t : State} (h : Stable s t) (sp : t.sp = s.sp)
    (fp : t.regs.read 29 = s.regs.read 29) (lr : t.regs.read 30 = s.regs.read 30) :
    Frame s t := by
  refine ⟨?_, ?_⟩
  · intro i bound
    by_cases a : i = 29
    · simpa only [a] using fp
    by_cases b : i = 30
    · simpa only [b] using lr
    exact h.2 i bound a b
  · have preserved := congrArg (fun u : State =>
      {u with regs := s.regs, sp := s.sp, pc := s.pc, pstate := s.pstate, mem := s.mem}) h.1
    cases s
    cases t
    simp [ambient] at preserved
    simp at sp ⊢
    exact ⟨preserved.1, sp, preserved.2⟩

def instructions : List Instr :=
  [.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-80)),
   .addSubImm .W64 .ADD (.gpr 29) .sp 0 false,
   .ldr .W64 .X64 false .x9 (.Offset .x1 8),
   .addSubImm .W64 .SUBS .xzr .x9 8 false,
   .bCond .CC 164,
   .ldr .W64 .X64 false .x9 (.Offset .x1 16),
   .addSubImm .W64 .SUBS .xzr .x9 64 false,
   .bCond .CC 152,
   .stp .W64 .x0 .x2 (.Offset .sp 56),
   .str .X64 .x3 (.Offset .sp 72),
   .ldr .W64 .X64 false .x9 (.Offset .x1 0),
   .addSubImm .W64 .SUBS .xzr .x9 8 false,
   .bCond .CC 140,
   .addSubImm .W64 .SUBS .xzr .x9 72 false,
   .bCond .HI 132,
   .ldr .W32 .B8 false .x10 (.Offset .x0 0),
   .addSubImm .W32 .SUBS .xzr .x10 48 false,
   .bCond .NE 120,
   .ldr .W32 .B8 false .x10 (.Offset .x0 1),
   .addSubImm .W64 .SUB .x11 .x9 2 false,
   .addSubShift .W64 .SUBS .xzr .x10 .x11 .LSL 0,
   .bCond .NE 104,
   .moveWide .W64 .MOVZ .x10 2 0,
   .stp .W64 .x9 .x10 (.Offset .sp 16),
   .moveWide .W64 .MOVZ .x9 8 0,
   .moveWide .W64 .MOVZ .x10 32 0,
   .stp .W64 .x9 .x10 (.Offset .sp 32),
   .addSubImm .W64 .ADD .x1 .sp 16 false,
   .addSubImm .W64 .ADD .x2 .sp 48 false,
   .bl (-372),
   .ldr .W64 .X64 false .x9 (.Offset .sp 48),
   .cbz .W64 false .x9 64,
   .str .X64 .x9 (.Offset .sp 24),
   .ldr .W64 .X64 false .x0 (.Offset .sp 56),
   .addSubImm .W64 .ADD .x1 .sp 16 false,
   .addSubImm .W64 .ADD .x2 .sp 48 false,
   .ldr .W64 .X64 false .x3 (.Offset .sp 72),
   .addSubImm .W64 .ADD .x3 .x3 32 false,
   .bl (-408),
   .ldr .W64 .X64 false .x9 (.Offset .sp 48),
   .ldr .W64 .X64 false .x10 (.Offset .sp 16),
   .addSubShift .W64 .SUBS .xzr .x9 .x10 .LSL 0,
   .bCond .NE 20,
   .moveWide .W64 .MOVZ .x9 1 0,
   .b 16,
   .moveWide .W64 .MOVZ .x0 1 0,
   .b 20,
   .moveWide .W64 .MOVZ .x9 0 0,
   .ldr .W64 .X64 false .x2 (.Offset .sp 64),
   .str .X64 .x9 (.Offset .x2 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 80),
   .ret .lr]

theorem decodeImage : words.map decode = instructions.map some := by decide +kernel

theorem fetchSame (base integer : Address) (s : State) :
    (program base).fetchMem s.mem s.pc =
      (Quic.DerIntGet.ARM64.program integer).fetchMem s.mem s.pc := by
  rfl

theorem evalSame (base integer : Address) (i : Instr) (s : State) :
    eval base integer false i s = (Quic.DerIntGet.ARM64.program integer).evalInst i s := by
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

def StableExecutes (base integer : Address) (es : List Access) (s t : State) : Prop :=
  Executes base integer es s t ∧ Stable s t

theorem appendStable {base integer es fs s u t}
    (a : StableExecutes base integer es s u) (b : StableExecutes base integer fs u t) :
    StableExecutes base integer (es ++ fs) s t :=
  ⟨append a.1 b.1, a.2.trans b.2⟩

theorem observe_pc (inst : Instr) (s : State) : (observe inst s).pc = s.pc := by
  unfold observe
  split <;> try rfl
  unfold Quic.DerIntGet.ARM64.observe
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

end Quic.DerSigGet.ARM64
