import Proofs.QuicLayoutARM64Frame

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
      (site : ∃ k : Fin words.length, s.pc = prog.base + BitVec.ofNat 64 (4 * k.val) ∧
        decode words[k.val] = some i)
      (remaining : BeforeReturn prog (prog.evalInst i s) trace t) :
      BeforeReturn prog s (observe s i :: trace) t

theorem BeforeReturn.thenReturn {prog : Program} {s t u : State} {xs ys}
    (first : BeforeReturn prog s xs t) (suffix : Fetched prog t ys u) :
    Fetched prog s (xs ++ ys) u := by
  induction first with
  | nil => exact suffix
  | next running fetch ordinary _ _ ih =>
    exact Fetched.next running fetch ordinary (ih suffix)

theorem BeforeReturn.atWord {base : Address} {s t : State} {i : Instr}
    (index : Fin words.length) (code : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * index.val))
    (decoded : decode words[index.val] = some i) (ordinary : ∀ r, i ≠ .ret r)
    (execution : (program base).evalInst i s = t) :
    BeforeReturn (program base) s [observe s i] t := by
  have fetch := fetchAt code index
  rw [← pc, decoded] at fetch
  apply BeforeReturn.next running fetch ordinary ⟨index, pc, decoded⟩
  rw [execution]
  exact BeforeReturn.nil t

theorem BeforeReturn.join {prog : Program} {s t u : State} {xs ys}
    (first : BeforeReturn prog s xs t) (second : BeforeReturn prog t ys u) :
    BeforeReturn prog s (xs ++ ys) u := by
  induction first with
  | nil => exact second
  | next running fetch ordinary site _ ih =>
    exact BeforeReturn.next running fetch ordinary site (ih second)

theorem decodedFrame {k : Fin words.length} {i : Instr} (decoded : decode words[k.val] = some i) :
    frameInstruction i = true := by
  have inScope := List.getElem_mem (l := words) k.isLt
  have checked := List.all_eq_true.mp frameDecoded _ inScope
  simpa only [decoded, Option.map_some, Option.getD_some] using checked

theorem BeforeReturn.frame {prog : Program} {s t : State} {xs}
    (path : BeforeReturn prog s xs t) : Frame s t := by
  induction path with
  | nil => exact Frame.refl _
  | next _ _ _ scope _ ih =>
    obtain ⟨_, _, decoded⟩ := scope
    exact (frameStep _ _ _ (decodedFrame decoded)).trans ih

/-- An invocation with a fetched path inside the linked words and a fetched LR return. -/
inductive Scoped (base : Address) : State → List Observation → State → Prop where
  | returned {s m : State} {path : List Observation}
      (first : BeforeReturn (program base) s path m)
      (index : Fin words.length)
      (pc : m.pc = base + BitVec.ofNat 64 (4 * index.val))
      (running : m.status = .Running)
      (fetch : (program base).fetchMem m.mem m.pc = some (.ret (.gpr 30))) :
      Scoped base s (path ++ [observe m (.ret (.gpr 30))]) (m.setPC (m.readReg64 (.gpr 30)))

theorem Scoped.fetched {base : Address} {s t : State} {trace} (run : Scoped base s trace t) :
    Fetched (program base) s trace t := by
  cases run with
  | returned pre _ _ live fetch => exact pre.thenReturn (Fetched.ret live fetch)

theorem Scoped.retWord {base : Address} {s : State} (index : Fin words.length)
    (code : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * index.val))
    (decoded : decode words[index.val] = some (.ret (.gpr 30))) :
    Scoped base s [observe s (.ret (.gpr 30))] (s.setPC (s.readReg64 (.gpr 30))) := by
  have fetch := fetchAt code index
  rw [← pc, decoded] at fetch
  exact Scoped.returned (BeforeReturn.nil s) index pc running fetch

theorem BeforeReturn.thenScoped {base : Address} {s t u : State} {xs ys}
    (first : BeforeReturn (program base) s xs t) (suffix : Scoped base t ys u) :
    Scoped base s (xs ++ ys) u := by
  cases suffix with
  | returned pre index pc running fetch =>
    rw [← List.append_assoc]
    exact Scoped.returned (first.join pre) index pc running fetch

theorem Scoped.abi {base : Address} {s t : State} {trace} (run : Scoped base s trace t) :
    Frame s t ∧ t.pc = s.readReg64 (.gpr 30) ∧ t.status = .Running := by
  cases run with
  | returned pre _ _ live _ =>
    have saved := pre.frame
    refine ⟨saved.trans ⟨rfl, fun _ _ => rfl⟩, ?_, live⟩
    exact saved.protectedRegs 30 (by decide)

open Quic.Baseline (Region)
open Quic.Put24.Contract (Event Fits)
open Quic.Layout.Registered (armImage)

set_option maxRecDepth 8192

private theorem fetchFits (base : Address) (k : Fin words.length)
    (region : (Region.mk base armImage.length).Valid) :
    Fits ⟨base, armImage.length⟩ (⟨.fetch, base + BitVec.ofNat 64 (4 * k.val), 4⟩ : Event) := by
  have size : armImage.length = 392 := by decide
  have bound : words.length = 98 := by decide
  have index := k.isLt
  change base.toNat + armImage.length ≤ 2^64 at region
  have small : 4 * k.val < 2^64 := by omega
  have noWrap : base.toNat + 4 * k.val < 2^64 := by omega
  unfold Fits
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt noWrap]
  omega

def FetchFootprint (base : Address) (trace : List Observation) : Prop :=
  ∀ o ∈ trace, ∀ e ∈ o.fetch, e.kind = .fetch ∧ Fits ⟨base, armImage.length⟩ e

private theorem observeFetch (base : Address) (s : State) (i : Instr)
    (k : Fin words.length) (pc : s.pc = base + BitVec.ofNat 64 (4 * k.val))
    (region : (Region.mk base armImage.length).Valid) :
    ∀ e ∈ (observe s i).fetch, e.kind = .fetch ∧ Fits ⟨base, armImage.length⟩ e := by
  intro e member
  change e ∈ [⟨.fetch, s.pc, 4⟩] at member
  rw [List.mem_singleton] at member
  rw [member, pc]
  exact ⟨rfl, fetchFits base k region⟩

theorem BeforeReturn.fetchFootprint {prog : Program} {s t : State} {xs}
    (path : BeforeReturn prog s xs t)
    (region : (Region.mk prog.base armImage.length).Valid) :
    FetchFootprint prog.base xs := by
  induction path with
  | nil =>
    intro o impossible
    cases impossible
  | next _ _ _ site _ ih =>
    intro o member
    rcases List.mem_cons.mp member with rfl | more
    · obtain ⟨k, pc, _⟩ := site
      exact observeFetch _ _ _ k pc region
    · exact ih o more

theorem Scoped.fetchFootprint {base : Address} {s t : State} {trace} (run : Scoped base s trace t)
    (region : (Region.mk base armImage.length).Valid) : FetchFootprint base trace := by
  cases run with
  | returned pre k pc _ _ =>
    intro o member
    rcases List.mem_append.mp member with more | last
    · exact pre.fetchFootprint region o more
    · rw [List.mem_singleton] at last
      rw [last]
      exact observeFetch _ _ _ k pc region

end Quic.Layout.ARM64
