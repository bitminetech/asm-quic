import Expected.QuicLayoutARM64

namespace Quic.Layout.ARM64

open Quic.Baseline (Address)
open Arm64

/-- Fetch the scoped instruction from the actual memory and execution permissions. -/
theorem fetchAt {base : Address} {memory : Memory} (loaded : HasImage base memory)
    (i : Fin words.length) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      decode words[i.val] := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, not_true_eq_false, ne_eq]

def layoutInstruction : Instr → Bool
  | .ldr .W64 .X64 false (.gpr _) (.Offset (.gpr _) _) => true
  | .str .X64 (.gpr _) (.Offset (.gpr _) _) => true
  | .addSubImm .W64 _ _ _ _ _ | .addSubShift .W64 _ _ _ _ _ _
  | .bCond _ _ | .cbz .W64 _ (.gpr _) _ | .moveWide .W64 _ (.gpr _) _ _
  | .bitfield .W64 .UBFM (.gpr _) (.gpr _) _ _
  | .logicalImm .W64 .AND (.gpr _) (.gpr _) _
  | .logicalShift .W64 _ _ _ _ _ _
  | .dataProc3 .W64 .MADD (.gpr _) (.gpr _) (.gpr _) _
  | .ret (.gpr 30) => true
  | _ => false

theorem decode_supported :
    words.all (fun word => (decode word).isSome && ((decode word).map layoutInstruction).getD false) =
      true := by decide +kernel

theorem fetched_deterministic {p : Program} {s t u : State} {a b}
    (one : Fetched p s a t) (two : Fetched p s b u) : a = b ∧ t = u := by
  induction one generalizing b u with
  | ret run fetch =>
    cases two with
    | ret _ again => cases Option.some.inj (fetch.symm.trans again); exact ⟨rfl, rfl⟩
    | next _ again onward _ => exact (onward _ (Option.some.inj (again.symm.trans fetch))).elim
  | next run fetch onward rest ih =>
    cases two with
    | ret _ again => exact (onward _ (Option.some.inj (fetch.symm.trans again))).elim
    | next _ again _ tail =>
      cases Option.some.inj (fetch.symm.trans again)
      obtain ⟨rfl, rfl⟩ := ih tail
      exact ⟨rfl, rfl⟩

end Quic.Layout.ARM64

namespace Quic.Layout.ARM64

open Arm64
open Quic.Baseline (Address)
open Registered (Observation)

/-- A fetched path ending before the caller continuation. -/
inductive BeforeReturn (prog : Program) : State → List Observation → State → Prop where
  | nil (s : State) : BeforeReturn prog s [] s
  | next {s t : State} {i : Instr} {trace : List Observation}
      (running : s.status = .Running)
      (fetch : prog.fetchMem s.mem s.pc = some i)
      (ordinary : ∀ r, i ≠ .ret r)
      (remaining : BeforeReturn prog (prog.evalInst i s) trace t) :
      BeforeReturn prog s (observe s i :: trace) t

theorem BeforeReturn.thenReturn {prog : Program} {s t u : State} {xs ys}
    (first : BeforeReturn prog s xs t) (suffix : Fetched prog t ys u) :
    Fetched prog s (xs ++ ys) u := by
  induction first with
  | nil => exact suffix
  | next running fetch ordinary _ ih =>
    exact Fetched.next running fetch ordinary (ih suffix)

theorem BeforeReturn.atWord {base : Address} {s t : State} {i : Instr}
    (index : Fin words.length) (code : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * index.val))
    (decoded : decode words[index.val] = some i) (ordinary : ∀ r, i ≠ .ret r)
    (execution : (program base).evalInst i s = t) :
    BeforeReturn (program base) s [observe s i] t := by
  have fetch := fetchAt code index
  rw [← pc, decoded] at fetch
  apply BeforeReturn.next running fetch ordinary
  rw [execution]
  exact BeforeReturn.nil t

theorem BeforeReturn.join {prog : Program} {s t u : State} {xs ys}
    (first : BeforeReturn prog s xs t) (second : BeforeReturn prog t ys u) :
    BeforeReturn prog s (xs ++ ys) u := by
  induction first with
  | nil => exact second
  | next running fetch ordinary _ ih =>
    exact BeforeReturn.next running fetch ordinary (ih second)

end Quic.Layout.ARM64
