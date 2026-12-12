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

theorem decodedProperty {property : Instr → Bool} {k : Fin words.length} {i : Instr}
    (checked : words.all (fun word => ((decode word).map property).getD false) = true)
    (decoded : decode words[k.val] = some i) : property i = true := by
  have inScope := List.getElem_mem (l := words) k.isLt
  have got := List.all_eq_true.mp checked _ inScope
  simpa only [decoded, Option.map_some, Option.getD_some] using got

theorem decodedFrame {k : Fin words.length} {i : Instr} (decoded : decode words[k.val] = some i) :
    frameInstruction i = true := decodedProperty frameDecoded decoded

theorem BeforeReturn.frame {prog : Program} {s t : State} {xs}
    (path : BeforeReturn prog s xs t) : Frame s t := by
  induction path with
  | nil => exact Frame.refl _
  | next _ _ ordinary scope _ ih =>
    obtain ⟨_, _, decoded⟩ := scope
    exact (ordinaryEffect _ _ _ (decodedFrame decoded) ordinary).frame.trans ih

/-- An invocation with a fetched path inside the linked words and a fetched LR return. -/
inductive Scoped (base : Address) : State → List Observation → State → Prop where
  | returned {s m : State} {path : List Observation}
      (first : BeforeReturn (program base) s path m)
      (index : Fin words.length)
      (pc : m.pc = base + BitVec.ofNat 64 (4 * index.val))
      (running : m.status = .Running)
      (decoded : decode words[index.val] = some (.ret (.gpr 30)))
      (fetch : (program base).fetchMem m.mem m.pc = some (.ret (.gpr 30))) :
      Scoped base s (path ++ [observe m (.ret (.gpr 30))]) (m.setPC (m.readReg64 (.gpr 30)))

theorem Scoped.fetched {base : Address} {s t : State} {trace} (run : Scoped base s trace t) :
    Fetched (program base) s trace t := by
  cases run with
  | returned pre _ _ live _ fetch => exact pre.thenReturn (Fetched.ret live fetch)

theorem Scoped.retWord {base : Address} {s : State} (index : Fin words.length)
    (code : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * index.val))
    (decoded : decode words[index.val] = some (.ret (.gpr 30))) :
    Scoped base s [observe s (.ret (.gpr 30))] (s.setPC (s.readReg64 (.gpr 30))) := by
  have fetch := fetchAt code index
  rw [← pc, decoded] at fetch
  exact Scoped.returned (BeforeReturn.nil s) index pc running decoded fetch

theorem BeforeReturn.thenScoped {base : Address} {s t u : State} {xs ys}
    (first : BeforeReturn (program base) s xs t) (suffix : Scoped base t ys u) :
    Scoped base s (xs ++ ys) u := by
  cases suffix with
  | returned pre index pc running decoded fetch =>
    rw [← List.append_assoc]
    exact Scoped.returned (first.join pre) index pc running decoded fetch

theorem Scoped.abi {base : Address} {s t : State} {trace} (run : Scoped base s trace t) :
    Frame s t ∧ t.pc = s.readReg64 (.gpr 30) ∧ t.status = .Running := by
  cases run with
  | returned pre _ _ live _ _ =>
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
  | returned pre k pc _ _ _ =>
    intro o member
    rcases List.mem_append.mp member with more | last
    · exact pre.fetchFootprint region o more
    · rw [List.mem_singleton] at last
      rw [last]
      exact observeFetch _ _ _ k pc region

private def goodAdvance (k : Nat) (i : Instr) : Bool :=
  match i with
  | .ret _ => true
  | _ => branchOffset i != 0 && (branchOffset i).toNat % 4 == 0 &&
      decide (4 * k + (branchOffset i).toNat < armImage.length) &&
      decide (4 * (k + 1) < armImage.length)

private theorem checkedAdvance :
    ((List.finRange words.length).all fun k =>
      ((decode words[k.val]).map (goodAdvance k.val)).getD false) = true := by
  decide +kernel

private theorem goodAdvance_at {k : Fin words.length} {i : Instr}
    (decoded : decode words[k.val] = some i) : goodAdvance k.val i = true := by
  have hit := List.all_eq_true.mp checkedAdvance k (by simp)
  simpa only [decoded, Option.map_some, Option.getD_some] using hit

theorem offsetNat {base : Address} (off : Nat)
    (region : (Region.mk base armImage.length).Valid) (bounded : off < armImage.length) :
    (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
  change base.toNat + armImage.length ≤ 2^64 at region
  have small : off < 2^64 := by omega
  have sum : base.toNat + off < 2^64 := by omega
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt sum]

private theorem nextOffset (k : Fin words.length) (i : Instr)
    (decoded : decode words[k.val] = some i) (ordinary : ∀ r, i ≠ .ret r) :
    0 < (branchOffset i).toNat ∧ 4 * k.val + (branchOffset i).toNat < armImage.length ∧
    4 * k.val + 4 < armImage.length := by
  have checked := goodAdvance_at decoded
  cases i <;> try (exfalso; exact ordinary _ rfl)
  all_goals
    change (branchOffset _ != 0 && (branchOffset _).toNat % 4 == 0 &&
      decide (4 * k.val + (branchOffset _).toNat < armImage.length) &&
      decide (4 * (k.val + 1) < armImage.length)) = true at checked
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    have ne := bne_iff_ne.mp checked.1.1.1
    refine ⟨Nat.pos_of_ne_zero ?_, checked.1.2, by have h := checked.2; omega⟩
    intro zero
    apply ne
    exact BitVec.eq_of_toNat_eq zero

private theorem progresses {prog : Program} {s : State} {i : Instr} {k : Fin words.length}
    (region : (Region.mk prog.base armImage.length).Valid)
    (pc : s.pc = prog.base + BitVec.ofNat 64 (4 * k.val))
    (decoded : decode words[k.val] = some i) (ordinary : ∀ r, i ≠ .ret r)
    (live : (prog.evalInst i s).status = .Running) :
    s.pc.toNat < (prog.evalInst i s).pc.toNat := by
  have ⟨positive, branchBounds, forwardBounds⟩ := nextOffset k i decoded ordinary
  have small : 4 * k.val < armImage.length := by omega
  have pcNat : s.pc.toNat = prog.base.toNat + 4 * k.val := by
    rw [pc, offsetNat _ region small]
  have effect := ordinaryEffect prog i s (decodedFrame decoded) ordinary
  rcases effect.control live with advance | branch
  · have successor : (prog.evalInst i s).pc = prog.base + BitVec.ofNat 64 (4 * k.val + 4) := by
      rw [advance, pc, BitVec.ofNat_add, ← BitVec.add_assoc]
      rfl
    rw [successor, offsetNat _ region forwardBounds, pcNat]
    omega
  · have restored : BitVec.ofNat 64 (branchOffset i).toNat = branchOffset i := by
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have successor : (prog.evalInst i s).pc =
        prog.base + BitVec.ofNat 64 (4 * k.val + (branchOffset i).toNat) := by
      rw [branch, pc, BitVec.ofNat_add, ← BitVec.add_assoc, restored]
    rw [successor, offsetNat _ region branchBounds, pcNat]
    omega

theorem siteIndex {base : Address} {k j : Fin words.length}
    (region : (Region.mk base armImage.length).Valid)
    (same : base + BitVec.ofNat 64 (4 * k.val) = base + BitVec.ofNat 64 (4 * j.val)) :
    k = j := by
  have n := congrArg BitVec.toNat same
  have size : armImage.length = 392 := by decide
  have bound : words.length = 98 := by decide
  have insideK := k.isLt
  have insideJ := j.isLt
  rw [offsetNat _ region (by omega), offsetNat _ region (by omega)] at n
  exact Fin.ext (by omega)

theorem successorIndex {prog : Program} {s : State} {i : Instr} {k j : Fin words.length}
    (region : (Region.mk prog.base armImage.length).Valid)
    (pc : s.pc = prog.base + BitVec.ofNat 64 (4 * k.val))
    (decoded : decode words[k.val] = some i) (ordinary : ∀ r, i ≠ .ret r)
    (live : (prog.evalInst i s).status = .Running)
    (next : (prog.evalInst i s).pc = prog.base + BitVec.ofNat 64 (4 * j.val)) :
    j.val = k.val + 1 ∨ j.val = k.val + (branchOffset i).toNat / 4 := by
  have ⟨positive, branchBounds, forwardBounds⟩ := nextOffset k i decoded ordinary
  have effect := ordinaryEffect prog i s (decodedFrame decoded) ordinary
  have width : words.length = 98 := by decide
  have bytes : armImage.length = 392 := by decide
  have bound := j.isLt
  have nextNat : (prog.evalInst i s).pc.toNat = prog.base.toNat + 4 * j.val := by
    rw [next, offsetNat _ region (by omega)]
  rcases effect.control live with advance | branch
  · have successor : (prog.evalInst i s).pc = prog.base + BitVec.ofNat 64 (4 * k.val + 4) := by
      rw [advance, pc, BitVec.ofNat_add, ← BitVec.add_assoc]
      rfl
    rw [successor, offsetNat _ region forwardBounds] at nextNat
    exact Or.inl (by omega)
  · have restore : BitVec.ofNat 64 (branchOffset i).toNat = branchOffset i := by
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have successor : (prog.evalInst i s).pc =
        prog.base + BitVec.ofNat 64 (4 * k.val + (branchOffset i).toNat) := by
      rw [branch, pc, BitVec.ofNat_add, ← BitVec.add_assoc, restore]
    rw [successor, offsetNat _ region branchBounds] at nextNat
    exact Or.inr (by omega)

theorem BeforeReturn.entryRunning {prog : Program} {s t : State} {xs}
    (path : BeforeReturn prog s xs t) (last : t.status = .Running) : s.status = .Running := by
  cases path with
  | nil => exact last
  | next live _ _ _ _ => exact live

theorem BeforeReturn.pcMonotone {prog : Program} {s t : State} {xs}
    (path : BeforeReturn prog s xs t) (last : t.status = .Running)
    (region : (Region.mk prog.base armImage.length).Valid) :
    s.pc.toNat ≤ t.pc.toNat := by
  induction path with
  | nil => exact Nat.le_refl _
  | next _ _ ordinary site remaining ih =>
    obtain ⟨k, pc, decoded⟩ := site
    exact Nat.le_trans (Nat.le_of_lt (progresses region pc decoded ordinary (remaining.entryRunning last))) (ih last)

theorem BeforeReturn.sitesBetween {prog : Program} {s t : State} {xs}
    (path : BeforeReturn prog s xs t) (last : t.status = .Running)
    (region : (Region.mk prog.base armImage.length).Valid) :
    ∀ o ∈ xs, s.pc.toNat ≤ o.pc.toNat ∧ o.pc.toNat < t.pc.toNat := by
  induction path with
  | nil =>
    intro o membership
    cases membership
  | next _ _ ordinary site remaining ih =>
    obtain ⟨k, pc, decoded⟩ := site
    have advance := progresses region pc decoded ordinary (remaining.entryRunning last)
    intro o membership
    rcases List.mem_cons.mp membership with rfl | more
    · exact ⟨Nat.le_refl _, Nat.lt_of_lt_of_le advance (remaining.pcMonotone last region)⟩
    · obtain ⟨first, final⟩ := ih last o more
      exact ⟨Nat.le_trans (Nat.le_of_lt advance) first, final⟩

theorem BeforeReturn.regPreserved {prog : Program} {s t : State} {xs}
    (path : BeforeReturn prog s xs t) (last : t.status = .Running)
    (region : (Region.mk prog.base armImage.length).Valid)
    (r : Reg)
    (safe : ∀ k : Fin words.length, ∀ i,
      s.pc.toNat ≤ (prog.base + BitVec.ofNat 64 (4 * k.val)).toNat →
      (prog.base + BitVec.ofNat 64 (4 * k.val)).toNat < t.pc.toNat →
      decode words[k.val] = some i → r ≠ destination i) :
    t.readReg64 r = s.readReg64 r := by
  induction path with
  | nil => rfl
  | next _ _ ordinary site remaining ih =>
    obtain ⟨k, pc, decoded⟩ := site
    have advance := progresses region pc decoded ordinary (remaining.entryRunning last)
    have final := remaining.pcMonotone last region
    have head := safe k _ (by rw [← pc]; exact Nat.le_refl _) (by rw [← pc]; omega) decoded
    have result := ih last (fun k i before after decoded =>
      safe k i (Nat.le_trans (Nat.le_of_lt advance) before) after decoded)
    exact result.trans ((ordinaryEffect prog _ _ (decodedFrame decoded) ordinary).preserved r head)

theorem BeforeReturn.observeMember {prog : Program} {s t : State} {xs}
    (path : BeforeReturn prog s xs t) (o : Observation) (member : o ∈ xs) :
    ∃ (u : State) (i : Instr) (k : Fin words.length) (ys : List Observation),
      BeforeReturn prog s ys u ∧ u.status = .Running ∧
      u.pc = prog.base + BitVec.ofNat 64 (4 * k.val) ∧
      decode words[k.val] = some i ∧ o = observe u i := by
  induction path with
  | nil => cases member
  | @next source target i trace running fetch ordinary site remaining ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · obtain ⟨k, pc, decoded⟩ := site
      exact ⟨source,i,k,[],BeforeReturn.nil source,running,pc,decoded,rfl⟩
    · obtain ⟨u,j,k,ys,first,live,pc,decoded,obs⟩ := ih tail
      exact ⟨u,j,k,observe source i :: ys,
        BeforeReturn.next running fetch ordinary site first,live,pc,decoded,obs⟩

def ReadPorts (s : State) (trace : List Observation) : Prop :=
  ∀ o ∈ trace, ∀ e ∈ o.reads,
    e.kind = .read ∧
      ((∃ i ∈ Registered.configOffsets, e.address = configPtr s + BitVec.ofNat 64 i ∧ e.width = 8) ∨
        (e.address = extentPtr s ∨ e.address = extentPtr s + 8) ∧ e.width = 8)

private def checkPorts (k : Nat) (i : Instr) : Bool :=
  (if k < 78 then decide (Reg.gpr 0 ≠ destination i) && decide (Reg.gpr 1 ≠ destination i) else true) &&
  match i with
  | .ldr _ .X64 _ (.gpr _) (.Offset (.gpr b) o) =>
    decide (k < 78) && ((b == 0 && Registered.configOffsets.contains o.toNat) || (b == 1 && (o == 0 || o == 8)))
  | _ => true

private theorem checkedPorts :
    ((List.finRange words.length).all fun k =>
      ((decode words[k.val]).map (checkPorts k.val)).getD false) = true := by
  decide +kernel

private theorem ports_at {k : Fin words.length} {i : Instr}
    (decoded : decode words[k.val] = some i) : checkPorts k.val i = true := by
  have hit := List.all_eq_true.mp checkedPorts k (by simp)
  simpa only [decoded, Option.map_some, Option.getD_some] using hit

theorem portRegister {k : Fin words.length} {i : Instr} (inside : k.val < 78)
    (decoded : decode words[k.val] = some i) :
    Reg.gpr 0 ≠ destination i ∧ Reg.gpr 1 ≠ destination i := by
  have checked := ports_at decoded
  unfold checkPorts at checked
  rw [if_pos inside, Bool.and_eq_true, Bool.and_eq_true] at checked
  exact ⟨of_decide_eq_true checked.1.1, of_decide_eq_true checked.1.2⟩

theorem offsetSite (base : Address) (k : Fin words.length)
    (region : (Region.mk base armImage.length).Valid) :
    (base + BitVec.ofNat 64 (4 * k.val)).toNat = base.toNat + 4 * k.val := by
  have bound : words.length = 98 := by decide
  have size : armImage.length = 392 := by decide
  have index := k.isLt
  exact offsetNat _ region (by omega)

private theorem registersBeforeRead {prog : Program} {s t : State} {xs}
    (path : BeforeReturn prog s xs t) (live : t.status = .Running)
    (region : (Region.mk prog.base armImage.length).Valid)
    (k : Fin words.length) (pc : t.pc = prog.base + BitVec.ofNat 64 (4 * k.val))
    (early : k.val < 78) :
    configPtr t = configPtr s ∧ extentPtr t = extentPtr s := by
  have within (j : Fin words.length) (earlier :
      (prog.base + BitVec.ofNat 64 (4 * j.val)).toNat < t.pc.toNat) : j.val < 78 := by
    rw [pc, offsetSite _ j region, offsetSite _ k region] at earlier
    omega
  exact ⟨path.regPreserved live region (.gpr 0)
      (fun j _ _ earlier decoded => (portRegister (within j earlier) decoded).1),
    path.regPreserved live region (.gpr 1)
      (fun j _ _ earlier decoded => (portRegister (within j earlier) decoded).2)⟩

theorem readPortCheck {k : Fin words.length} {w : Width} {signed : Bool}
    {d b : BitVec 5} {off : Address}
    (decoded : decode words[k.val] = some (.ldr w .X64 signed (.gpr d) (.Offset (.gpr b) off))) :
    k.val < 78 ∧
      ((b = 0 ∧ off.toNat ∈ Registered.configOffsets) ∨ (b = 1 ∧ (off = 0 ∨ off = 8))) := by
  have h := ports_at decoded
  rw [checkPorts, Bool.and_eq_true] at h
  have data := h.2
  change (decide (k.val < 78) &&
    ((b == 0 && Registered.configOffsets.contains off.toNat) || (b == 1 && (off == 0 || off == 8)))) = true at data
  simpa only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, decide_eq_true_eq] using data

theorem readPort {k : Fin words.length} {i : Instr} {u : State} {e : Event}
    (decoded : decode words[k.val] = some i) (member : e ∈ (observe u i).reads) :
    ∃ (b : BitVec 5) (off : Address), e = (⟨.read, u.readReg64 (.gpr b) + off, 8⟩ : Event) ∧
      k.val < 78 ∧
      ((b = 0 ∧ off.toNat ∈ Registered.configOffsets) ∨ (b = 1 ∧ (off = 0 ∨ off = 8))) := by
  cases i
  all_goals try (change e ∈ ([] : List Event) at member; cases member)
  case ldr w sz signed rt mode =>
    cases sz <;> cases rt <;> cases mode
    all_goals try (change e ∈ ([] : List Event) at member; cases member)
    rename_i src off
    cases src
    all_goals try (change e ∈ ([] : List Event) at member; cases member)
    rename_i b
    obtain ⟨early, ports⟩ := readPortCheck decoded
    simp only [observe, List.mem_singleton] at member
    exact ⟨b,off,member,early,ports⟩

theorem Scoped.readPorts {base : Address} {s t : State} {trace} (run : Scoped base s trace t)
    (region : (Region.mk base armImage.length).Valid) : ReadPorts s trace := by
  cases run with
  | returned first _ _ _ _ _ =>
    intro o member e data
    rcases List.mem_append.mp member with pre | tail
    · obtain ⟨u,i,k,ys,path,live,pc,decoded,rfl⟩ := first.observeMember o pre
      obtain ⟨b,off,rfl,early,source⟩ := readPort decoded data
      obtain ⟨configReg,extentReg⟩ := registersBeforeRead path live region k pc early
      refine ⟨rfl,?_⟩
      rcases source with ⟨rfl, offset⟩ | ⟨rfl, range⟩
      · left
        refine ⟨off.toNat, offset, ?_, rfl⟩
        change configPtr u + off = configPtr s + BitVec.ofNat 64 off.toNat
        rw [configReg, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · right
        refine ⟨?_,rfl⟩
        change extentPtr u + off = extentPtr s ∨ extentPtr u + off = extentPtr s + 8
        rw [extentReg]
        rcases range with rfl | rfl
        · exact Or.inl (BitVec.add_zero _)
        · exact Or.inr rfl
    · rw [List.mem_singleton] at tail
      rw [tail] at data
      cases data

def NoWrites (trace : List Observation) : Prop :=
  ∀ o ∈ trace, o.writes = []

def WritePorts (output : Address) (trace : List Observation) : Prop :=
  ∀ o ∈ trace, ∀ e ∈ o.writes,
    ∃ i : Nat, i + 8 ≤ resultSize ∧ e = (⟨.write, output + BitVec.ofNat 64 i, 8⟩ : Event)

theorem NoWrites.ports {trace : List Observation} (none : NoWrites trace) (output : Address) :
    WritePorts output trace := by
  intro o present e writes
  rw [none o present] at writes
  cases writes

theorem WritePorts.append {output : Address} {xs ys : List Observation}
    (before : WritePorts output xs) (after : WritePorts output ys) :
    WritePorts output (xs ++ ys) := by
  intro o present e writes
  rcases List.mem_append.mp present with hx | hy
  · exact before o hx e writes
  · exact after o hy e writes

private def writePortCheck (k : Nat) : Instr → Bool
  | .str .X64 (.gpr _) (.Offset (.gpr b) o) =>
    decide (87 ≤ k ∧ k < 93) && b == 3 && decide (o.toNat + 8 ≤ resultSize)
  | _ => true

private def checkStores (k : Nat) (i : Instr) : Bool :=
  (if 87 ≤ k then decide (Reg.gpr 3 ≠ destination i) else true) &&
  (if 87 ≤ k ∧ k < 93 then branchOffset i == 4 else true) &&
  writePortCheck k i

private theorem checkedStores :
    ((List.finRange words.length).all fun k =>
      ((decode words[k.val]).map (checkStores k.val)).getD false) = true := by
  decide +kernel

private theorem stores_at {k : Fin words.length} {i : Instr}
    (decoded : decode words[k.val] = some i) : checkStores k.val i = true := by
  have hit := List.all_eq_true.mp checkedStores k (by simp)
  simpa only [decoded, Option.map_some, Option.getD_some] using hit

private theorem storeRegister {k : Fin words.length} {i : Instr} (inside : 87 ≤ k.val)
    (decoded : decode words[k.val] = some i) : Reg.gpr 3 ≠ destination i := by
  have checked := stores_at decoded
  rw [checkStores, if_pos inside, Bool.and_eq_true, Bool.and_eq_true] at checked
  exact of_decide_eq_true checked.1.1

private theorem storeAdvance {k : Fin words.length} {i : Instr} (inside : 87 ≤ k.val ∧ k.val < 93)
    (decoded : decode words[k.val] = some i) : branchOffset i = 4 := by
  have checked := stores_at decoded
  rw [checkStores, if_pos inside, Bool.and_eq_true, Bool.and_eq_true] at checked
  exact beq_iff_eq.mp checked.1.2

private theorem writePort {k : Fin words.length} {i : Instr} {u : State} {e : Event}
    (decoded : decode words[k.val] = some i) (member : e ∈ (observe u i).writes) :
    ∃ off : Address, e = (⟨.write, u.readReg64 (.gpr 3) + off, 8⟩ : Event) ∧
      (87 ≤ k.val ∧ k.val < 93) ∧ off.toNat + 8 ≤ resultSize := by
  cases i
  all_goals try (change e ∈ ([] : List Event) at member; cases member)
  case str sz rt mode =>
    cases sz <;> cases rt <;> cases mode
    all_goals try (change e ∈ ([] : List Event) at member; cases member)
    rename_i src off
    cases src
    all_goals try (change e ∈ ([] : List Event) at member; cases member)
    rename_i b
    have h := stores_at decoded
    rw [checkStores, Bool.and_eq_true] at h
    have data := h.2
    change (decide (87 ≤ k.val ∧ k.val < 93) && b == 3 && decide (off.toNat + 8 ≤ resultSize)) = true at data
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at data
    obtain ⟨⟨inside, rfl⟩, bound⟩ := data
    refine ⟨off,?_,inside,bound⟩
    simpa only [observe, List.mem_singleton] using member

theorem Scoped.afterFirstStore {base : Address} {s t : State} {trace}
    (run : Scoped base s trace t) (entry : s.pc = base + 348)
    (region : (Region.mk base armImage.length).Valid) :
    WritePorts (s.readReg64 (.gpr 3)) trace := by
  cases run with
  | returned first _ _ _ _ _ =>
    intro o member e data
    rcases List.mem_append.mp member with pre | tail
    · obtain ⟨u,i,k,ys,path,live,pc,decoded,rfl⟩ := first.observeMember o pre
      obtain ⟨off,rfl,_,bound⟩ := writePort decoded data
      have start : s.pc.toNat = base.toNat + 348 := by
        rw [entry, ← show BitVec.ofNat 64 348 = 348 from rfl, offsetNat _ region (by decide)]
      have initialized := path.regPreserved live region (.gpr 3) (fun j _ later _ dec => by
        rw [start] at later
        change base.toNat + 348 ≤ (base + BitVec.ofNat 64 (4 * j.val)).toNat at later
        rw [offsetSite _ j region] at later
        exact storeRegister (by omega) dec)
      refine ⟨off.toNat,bound,?_⟩
      rw [initialized, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [List.mem_singleton] at tail
      rw [tail] at data
      cases data

private theorem storeCorridor {prog : Program} {s t : State} {xs}
    (path : BeforeReturn prog s xs t) (last : t.status = .Running)
    (region : (Region.mk prog.base armImage.length).Valid)
    (lower : prog.base.toNat + 348 ≤ s.pc.toNat) (upper : s.pc.toNat ≤ prog.base.toNat + 372) :
    t.pc.toNat ≤ prog.base.toNat + 372 := by
  induction path with
  | nil => exact upper
  | @next s t i trace _ _ ordinary site remaining ih =>
    obtain ⟨k,pc,decoded⟩ := site
    have atSite : s.pc.toNat = prog.base.toNat + 4 * k.val := by
      rw [pc, offsetSite _ k region]
    have lowerIndex : 87 ≤ k.val := by omega
    have upperIndex : k.val < 93 := by
      have kBound : k.val ≤ 93 := by omega
      apply Nat.lt_of_le_of_ne kBound
      intro equal
      have index : k = ⟨93, by decide⟩ := Fin.ext (by omega)
      subst k
      have ret : decode words[93] = some (.ret (.gpr 30)) := by decide +kernel
      exact ordinary _ (Option.some.inj (decoded.symm.trans ret))
    have forward := (ordinaryEffect prog i s (decodedFrame decoded) ordinary).control
      (remaining.entryRunning last)
    rw [storeAdvance ⟨lowerIndex, upperIndex⟩ decoded, or_self] at forward
    have siteNext : (prog.evalInst i s).pc = prog.base + BitVec.ofNat 64 (4 * k.val + 4) := by
      rw [forward, pc, BitVec.ofNat_add, ← BitVec.add_assoc]
      rfl
    have nextNat : (prog.evalInst i s).pc.toNat = prog.base.toNat + (4 * k.val + 4) := by
      rw [siteNext, offsetNat _ region]
      have size : armImage.length = 392 := by decide
      omega
    exact ih last (by omega) (by omega)

theorem BeforeReturn.noWritesOutsideStores {prog : Program} {s t : State} {xs}
    (path : BeforeReturn prog s xs t) (last : t.status = .Running)
    (region : (Region.mk prog.base armImage.length).Valid)
    (outside : t.pc.toNat ≤ prog.base.toNat + 348 ∨ prog.base.toNat + 372 < t.pc.toNat) :
    NoWrites xs := by
  induction path with
  | nil =>
    intro o member
    cases member
  | @next s t i trace _ _ ordinary site remaining ih =>
    obtain ⟨k,pc,decoded⟩ := site
    intro o member
    rcases List.mem_cons.mp member with rfl | more
    · apply List.eq_nil_iff_forall_not_mem.mpr
      intro e present
      obtain ⟨_,_,inside,_⟩ := writePort decoded present
      have stepLive := remaining.entryRunning last
      have atSite : s.pc.toNat = prog.base.toNat + 4 * k.val := by rw [pc, offsetSite _ k region]
      have advance := progresses region pc decoded ordinary stepLive
      have tail := remaining.pcMonotone last region
      have forward := (ordinaryEffect prog i s (decodedFrame decoded) ordinary).control stepLive
      rw [storeAdvance inside decoded, or_self] at forward
      have siteNext : (prog.evalInst i s).pc = prog.base + BitVec.ofNat 64 (4 * k.val + 4) := by
        rw [forward, pc, BitVec.ofNat_add, ← BitVec.add_assoc]
        rfl
      have nextNat : (prog.evalInst i s).pc.toNat = prog.base.toNat + (4 * k.val + 4) := by
        rw [siteNext, offsetNat _ region]
        have size : armImage.length = 392 := by decide
        omega
      have endBound := storeCorridor remaining last region (by omega) (by omega)
      omega
    · exact ih last outside o more

def ExtentReadsOnly (s : State) (trace : List Observation) : Prop :=
  ∀ o ∈ trace, ∀ e ∈ o.reads,
    e.kind = .read ∧ (e.address = extentPtr s ∨ e.address = extentPtr s + 8) ∧ e.width = 8

end Quic.Layout.ARM64
