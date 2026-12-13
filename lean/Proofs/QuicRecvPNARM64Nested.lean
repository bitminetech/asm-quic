import Proofs.QuicRangeInsertARM64Decode
import Proofs.QuicRangeRemoveARM64Steps
import Proofs.QuicRecvPNARM64Calls
import Proofs.QuicRecvPNARM64Exit
import Proofs.QuicRangeInsertARM64Call
import Proofs.QuicRangeRemoveARM64Call

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr retPC)

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem fetchAtOutside {base : Address} {code : Linked.Code} {s : State}
    (valid : (⟨base, code.bytes.length⟩ : Region).Valid)
    (away : ¬ (⟨base, code.bytes.length⟩ : Region).Contains s.pc)
    (starts : ∀ i ∈ code.starts, i < code.bytes.length) :
    fetchAt base code s = none := by
  have large : code.bytes.length ≤ (s.pc - base).toNat := addressOutside valid away
  unfold fetchAt
  apply if_neg
  intro member
  exact Nat.not_lt_of_ge large (starts _ (List.contains_iff_mem.mp member))

theorem recvStartsBound (os : OS) :
    ∀ i ∈ (Linked.recvCode os.profile).starts, i < (Linked.recvCode os.profile).bytes.length := by
  have starts : (Linked.recvCode os.profile).starts = (List.range 70).map (4 * ·) := by cases os <;> rfl
  have size : (Linked.recvCode os.profile).bytes.length = 280 := by cases os <;> decide
  rw [starts, size]
  intro i member
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp member
  have bound := List.mem_range.mp hj
  omega

theorem insertStartsBound (os : OS) :
    ∀ i ∈ (Linked.insertCode os.profile).starts, i < (Linked.insertCode os.profile).bytes.length := by
  have starts : (Linked.insertCode os.profile).starts = (List.range 32).map (4 * ·) := by cases os <;> rfl
  have size : (Linked.insertCode os.profile).bytes.length = 128 := by cases os <;> decide
  rw [starts, size]
  intro i member
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp member
  have bound := List.mem_range.mp hj
  omega

theorem nestedInsertFetch {os : OS} {l : Load os.profile} {b : Layout} {sp : Address}
    (g : Geometry l b sp) {s : State} (site : Fin Quic.RangeInsert.ARM64.words.length)
    (pc : s.pc = addr (Linked.insertEntry l) (4 * site.val)) {i : Instr}
    (fetched : (Quic.RangeInsert.ARM64.program (Linked.insertEntry l)).fetchMem s.mem s.pc = some i) :
    fetch l s = some (.insert, i) ∧ s.pc ≠ retPC l := by
  let rr : Region := ⟨l.actualEntry, (Linked.recvCode os.profile).bytes.length⟩
  let ir : Region := ⟨Linked.insertEntry l, (Linked.insertCode os.profile).bytes.length⟩
  have rm : rr ∈ codeRegions l := by simp [rr, codeRegions]
  have im : ir ∈ codeRegions l := by simp [ir, codeRegions]
  have len : ir.size = 128 := by cases os <;> rfl
  have index : site.val < 32 := site.isLt
  have bound : 4 * site.val < ir.size := by rw [len]; omega
  have ip : ir.Contains s.pc := pc.symm ▸ regionAt (codeValid g ir im) bound
  have absent : fetchAt l.actualEntry (Linked.recvCode os.profile) s = none :=
    fetchAtOutside (codeValid g rr rm) (fun rp => recvInsertDisjoint g _ rp ip) (recvStartsBound os)
  have starts : (Linked.insertCode os.profile).starts = (List.range 32).map (4 * ·) := by cases os <;> rfl
  have present : 4 * site.val ∈ (Linked.insertCode os.profile).starts := by
    rw [starts]
    exact List.mem_map.mpr ⟨site.val, List.mem_range.mpr index, rfl⟩
  have delta : (s.pc - Linked.insertEntry l).toNat = 4 * site.val := by
    rw [pc]
    exact relativeOffset _ (off := 4 * site.val) (by omega)
  have found : fetchAt (Linked.insertEntry l) (Linked.insertCode os.profile) s = some i := by
    unfold fetchAt
    rw [delta, if_pos (List.contains_iff_mem.mpr present)]
    exact fetched
  refine ⟨?_, codeNotReturn g im ip⟩
  simp [fetch, absent, found]

theorem nestedRemoveFetch {os : OS} {l : Load os.profile} {b : Layout} {sp : Address}
    (g : Geometry l b sp) {s : State} (site : Fin Quic.RangeRemove.ARM64.words.length)
    (pc : s.pc = addr (Linked.removeEntry l) (4 * site.val)) {i : Instr}
    (fetched : (Quic.RangeRemove.ARM64.program (Linked.removeEntry l)).fetchMem s.mem s.pc = some i) :
    fetch l s = some (.remove, i) ∧ s.pc ≠ retPC l := by
  let rr : Region := ⟨l.actualEntry, (Linked.recvCode os.profile).bytes.length⟩
  let ir : Region := ⟨Linked.insertEntry l, (Linked.insertCode os.profile).bytes.length⟩
  let dr : Region := ⟨Linked.removeEntry l, (Linked.removeCode os.profile).bytes.length⟩
  have rm : rr ∈ codeRegions l := by simp [rr, codeRegions]
  have im : ir ∈ codeRegions l := by simp [ir, codeRegions]
  have dm : dr ∈ codeRegions l := by simp [dr, codeRegions]
  have len : dr.size = 92 := by cases os <;> rfl
  have index : site.val < 23 := site.isLt
  have bound : 4 * site.val < dr.size := by rw [len]; omega
  have dp : dr.Contains s.pc := pc.symm ▸ regionAt (codeValid g dr dm) bound
  have absentRecv : fetchAt l.actualEntry (Linked.recvCode os.profile) s = none :=
    fetchAtOutside (codeValid g rr rm) (fun rp => recvRemoveDisjoint g _ rp dp) (recvStartsBound os)
  have absentInsert : fetchAt (Linked.insertEntry l) (Linked.insertCode os.profile) s = none :=
    fetchAtOutside (codeValid g ir im) (fun ip => insertRemoveDisjoint g _ ip dp) (insertStartsBound os)
  have starts : (Linked.removeCode os.profile).starts = (List.range 23).map (4 * ·) := by cases os <;> rfl
  have present : 4 * site.val ∈ (Linked.removeCode os.profile).starts := by
    rw [starts]
    exact List.mem_map.mpr ⟨site.val, List.mem_range.mpr index, rfl⟩
  have delta : (s.pc - Linked.removeEntry l).toNat = 4 * site.val := by
    rw [pc]
    exact relativeOffset _ (off := 4 * site.val) (by omega)
  have found : fetchAt (Linked.removeEntry l) (Linked.removeCode os.profile) s = some i := by
    unfold fetchAt
    rw [delta, if_pos (List.contains_iff_mem.mpr present)]
    exact fetched
  refine ⟨?_, codeNotReturn g dm dp⟩
  simp [fetch, absentRecv, absentInsert, found]

def LeafInstruction : Instr → Prop
  | .ldr .. | .str .X64 .. | .addSubImm .. | .addSubShift .. | .logicalShift ..
  | .moveWide .. | .bCond .. | .b .. | .ret .. => True
  | _ => False

instance (i : Instr) : Decidable (LeafInstruction i) := by
  cases i <;> simp only [LeafInstruction] <;> try infer_instance
  case str width _ _ => cases width <;> infer_instance

theorem leafEval {i : Instr} (allowed : LeafInstruction i) (p q : Program) (s : State) :
    p.evalInst i s = q.evalInst i s := by
  cases i <;> first | rfl | contradiction

theorem leafNoCall {p : Quic.Put24.Contract.Profile} {l : Load p} {i : Instr}
    (allowed : LeafInstruction i) (s t : State) : callsAt l i s t = [] := by
  cases i <;> first | rfl | contradiction

private theorem instrWriteRegMem (s : State) (width : Width) (r : Reg) (value : Word) :
    (s.writeReg width r value).mem = s.mem := by
  cases width <;> cases r <;> rfl

private theorem instrWriteReg64Mem (s : State) (r : Reg) (value : Word) :
    (s.writeReg64 r value).mem = s.mem := by cases r <;> rfl

theorem leafStoreShape {i : Instr} (allowed : LeafInstruction i) (p : Program) (s : State) :
    (p.evalInst i s).mem = s.mem ∨
      ∃ a v, (observe i s).write = some (a, 8) ∧ (p.evalInst i s).mem = s.mem.write64 a v := by
  cases i <;> try contradiction
  all_goals try (solve | exact Or.inl rfl)
  case ldr w size signed rt mode =>
    apply Or.inl
    simp only [Program.evalInst, execInstWithSvc, execLdr]
    split
    · rfl
    · split
      · rfl
      · simp only [State.advancePC, instrWriteRegMem]
        split
        · simp only [instrWriteReg64Mem]
        · rfl
  case str size rt mode =>
    cases size <;> try contradiction
    simp only [Program.evalInst, execInstWithSvc, execStr]
    split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · apply Or.inr
        refine ⟨(evalAddrMode s mode).1, s.readReg64 rt, rfl, ?_⟩
        simp only [State.advancePC, Memory.writeSized]
        split
        · simp only [instrWriteReg64Mem, State.setMem]
        · rfl
  case addSubImm =>
    apply Or.inl
    simp only [Program.evalInst, execInstWithSvc, execAddSubImm]
    split <;> simp only [State.advancePC, State.setPState, instrWriteRegMem]
  case addSubShift =>
    apply Or.inl
    simp only [Program.evalInst, execInstWithSvc, execAddSubShift]
    split <;> simp only [State.advancePC, State.setPState, instrWriteRegMem]
  case logicalShift =>
    apply Or.inl
    simp only [Program.evalInst, execInstWithSvc, execLogicalShift]
    split <;> simp only [State.advancePC, State.setPState, instrWriteRegMem]
  case bCond =>
    apply Or.inl
    simp only [Program.evalInst, execInstWithSvc]
    split <;> rfl

def insertAccess (e : Quic.RangeInsert.ARM64.Event) : Access :=
  match e.data with
  | .none => ⟨e.pc, e.pc, 4, none, none⟩
  | .some (.read a) => ⟨e.pc, e.pc, 4, some (a, 8), none⟩
  | .some (.write a) => ⟨e.pc, e.pc, 4, none, some (a, 8)⟩

def removeAccess (e : Quic.RangeRemove.ARM64.Event) : Access :=
  match e.data with
  | .none => ⟨e.pc, e.pc, 4, none, none⟩
  | .some (.read a) => ⟨e.pc, e.pc, 4, some (a, 8), none⟩
  | .some (.write a) => ⟨e.pc, e.pc, 4, none, some (a, 8)⟩

theorem stepEffect {p : Program} {s t : State} {i : Instr}
    (found : p.fetchMem s.mem s.pc = some i) (noExternal : p.externAt? s.pc = none)
    (step : Step p s t) : s.status = .Running ∧ t = p.evalInst i s := by
  cases step with
  | exec running fetched =>
    have eq := Option.some.inj (fetched.symm.trans found)
    subst i
    exact ⟨running, rfl⟩
  | halt_unmapped _ fetched _ => simp [found] at fetched
  | extern _ hook _ _ => simp [noExternal] at hook
  | extern_fault _ hook _ => simp [noExternal] at hook

private theorem insertInstruction (base : Address) (s : State) (site : Fin Quic.RangeInsert.ARM64.words.length)
    (pc : s.pc = addr base (4 * site.val)) :
    let i := Quic.RangeInsert.ARM64.instructions[site.val]'(by exact site.isLt)
    LeafInstruction i ∧ observe i s = insertAccess (Quic.RangeInsert.ARM64.observe base s site.val) := by
  obtain ⟨site, hi⟩ := site
  change site < 32 at hi
  have cases : site = 0 ∨ site = 1 ∨ site = 2 ∨ site = 3 ∨ site = 4 ∨ site = 5 ∨ site = 6 ∨ site = 7 ∨ site = 8 ∨ site = 9 ∨ site = 10 ∨ site = 11 ∨ site = 12 ∨ site = 13 ∨ site = 14 ∨ site = 15 ∨ site = 16 ∨ site = 17 ∨ site = 18 ∨ site = 19 ∨ site = 20 ∨ site = 21 ∨ site = 22 ∨ site = 23 ∨ site = 24 ∨ site = 25 ∨ site = 26 ∨ site = 27 ∨ site = 28 ∨ site = 29 ∨ site = 30 ∨ site = 31 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [LeafInstruction, observe, insertAccess, Quic.RangeInsert.ARM64.observe, Quic.RangeInsert.ARM64.event,
      Quic.RangeInsert.ARM64.instructions, pc, addr, evalAddrMode, MemWidth.bytes, State.readReg64,
      BitVec.sub_eq_add_neg, Quic.RangeInsert.ARM64.w]

private theorem removeInstruction (base : Address) (s : State) (site : Fin Quic.RangeRemove.ARM64.words.length)
    (pc : s.pc = addr base (4 * site.val)) :
    let i := Quic.RangeRemove.ARM64.instructions[site.val]'(by exact site.isLt)
    LeafInstruction i ∧ observe i s = removeAccess (Quic.RangeRemove.ARM64.observe base s site.val) := by
  obtain ⟨site, hi⟩ := site
  change site < 23 at hi
  have cases : site = 0 ∨ site = 1 ∨ site = 2 ∨ site = 3 ∨ site = 4 ∨ site = 5 ∨ site = 6 ∨ site = 7 ∨ site = 8 ∨ site = 9 ∨ site = 10 ∨ site = 11 ∨ site = 12 ∨ site = 13 ∨ site = 14 ∨ site = 15 ∨ site = 16 ∨ site = 17 ∨ site = 18 ∨ site = 19 ∨ site = 20 ∨ site = 21 ∨ site = 22 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [LeafInstruction, observe, removeAccess, Quic.RangeRemove.ARM64.observe, Quic.RangeRemove.ARM64.event,
      Quic.RangeRemove.ARM64.instructions, pc, addr, evalAddrMode, MemWidth.bytes, State.readReg64,
      BitVec.sub_eq_add_neg]

private theorem insertScalar (site : Fin Quic.RangeInsert.ARM64.words.length) :
    ScalarFrame (Quic.RangeInsert.ARM64.instructions[site.val]'(by exact site.isLt)) := by
  have h : ∀ j : Fin Quic.RangeInsert.ARM64.words.length,
      ScalarFrame (Quic.RangeInsert.ARM64.instructions[j.val]'(by exact j.isLt)) := by decide +kernel
  exact h site

theorem insertTraceFragment {os : OS} {l : Load os.profile} {b : Layout} {sp : Address}
    (g : Geometry l b sp) {s t : State} {events : List Quic.RangeInsert.ARM64.Event}
    (trace : Quic.RangeInsert.ARM64.Traced (Linked.insertEntry l) events s t)
    (image : HasImage (Linked.insertEntry l) (Linked.insertCode os.profile) s.mem)
    (apart : ∀ e ∈ events, ∀ a, (insertAccess e).write = some (a, 8) →
      ∀ i < (Linked.insertCode os.profile).bytes.length, ∀ j < 8,
        addr (Linked.insertEntry l) i ≠ addr a j) :
    Fragment l s (events.map insertAccess) [] t ∧
      HasImage (Linked.insertEntry l) (Linked.insertCode os.profile) t.mem := by
  induction trace with
  | nil => exact ⟨Fragment.done _, image⟩
  | @next s q t site e es pc observed step trace ih =>
    let i := Quic.RangeInsert.ARM64.instructions[site.val]'(by exact site.isLt)
    have found : (Quic.RangeInsert.ARM64.program (Linked.insertEntry l)).fetchMem s.mem s.pc = some i := by
      rw [pc]
      exact Quic.RangeInsert.ARM64.fetch_instruction (Linked.insertEntry l) s.mem (bindInsertText image) site
    obtain ⟨permitted, event⟩ := insertInstruction (Linked.insertEntry l) s site pc
    rw [observed] at event
    have step₁ := stepEffect found rfl step
    obtain ⟨loaded, nonreturn⟩ := nestedInsertFetch g site pc found
    have eval : q = (slice l .insert).evalInst i s := step₁.2.trans (leafEval permitted _ _ _)
    have nextImage : HasImage (Linked.insertEntry l) (Linked.insertCode os.profile) q.mem := by
      rw [eval]
      rcases leafStoreShape permitted (slice l .insert) s with keep | ⟨a, v, access, write⟩
      · rw [keep]
        exact image
      · rw [event] at access
        rw [write]
        exact write64KeepsImage image v (apart _ (List.mem_cons_self) a access)
    obtain ⟨rest, finalImage⟩ := ih nextImage (fun e he => apart e (List.mem_cons_of_mem _ he))
    rw [eval] at rest
    have start := Fragment.step step₁.1 nonreturn loaded (insertScalar site) rest
    rw [event, leafNoCall permitted, List.nil_append] at start
    exact ⟨start, finalImage⟩

private theorem removeScalar (site : Fin Quic.RangeRemove.ARM64.words.length) :
    ScalarFrame (Quic.RangeRemove.ARM64.instructions[site.val]'(by exact site.isLt)) := by
  have h : ∀ j : Fin Quic.RangeRemove.ARM64.words.length,
      ScalarFrame (Quic.RangeRemove.ARM64.instructions[j.val]'(by exact j.isLt)) := by decide +kernel
  exact h site

theorem removeTraceFragment {os : OS} {l : Load os.profile} {b : Layout} {sp : Address}
    (g : Geometry l b sp) {s t : State} {events : List Quic.RangeRemove.ARM64.Event}
    (trace : Quic.RangeRemove.ARM64.Traced (Linked.removeEntry l) events s t)
    (image : HasImage (Linked.removeEntry l) (Linked.removeCode os.profile) s.mem)
    (apart : ∀ e ∈ events, ∀ a, (removeAccess e).write = some (a, 8) →
      ∀ i < (Linked.removeCode os.profile).bytes.length, ∀ j < 8,
        addr (Linked.removeEntry l) i ≠ addr a j) :
    Fragment l s (events.map removeAccess) [] t ∧
      HasImage (Linked.removeEntry l) (Linked.removeCode os.profile) t.mem := by
  induction trace with
  | nil => exact ⟨Fragment.done _, image⟩
  | @next s q t site e es pc observed step trace ih =>
    let i := Quic.RangeRemove.ARM64.instructions[site.val]'(by exact site.isLt)
    have found : (Quic.RangeRemove.ARM64.program (Linked.removeEntry l)).fetchMem s.mem s.pc = some i := by
      rw [pc]
      exact Quic.RangeRemove.ARM64.fetch_instruction (bindRemoveText image) site
    obtain ⟨permitted, event⟩ := removeInstruction (Linked.removeEntry l) s site pc
    rw [observed] at event
    have step₁ := stepEffect found rfl step
    obtain ⟨loaded, nonreturn⟩ := nestedRemoveFetch g site pc found
    have eval : q = (slice l .remove).evalInst i s := step₁.2.trans (leafEval permitted _ _ _)
    have nextImage : HasImage (Linked.removeEntry l) (Linked.removeCode os.profile) q.mem := by
      rw [eval]
      rcases leafStoreShape permitted (slice l .remove) s with keep | ⟨a, v, access, write⟩
      · rw [keep]
        exact image
      · rw [event] at access
        rw [write]
        exact write64KeepsImage image v (apart _ (List.mem_cons_self) a access)
    obtain ⟨rest, finalImage⟩ := ih nextImage (fun e he => apart e (List.mem_cons_of_mem _ he))
    rw [eval] at rest
    have start := Fragment.step step₁.1 nonreturn loaded (removeScalar site) rest
    rw [event, leafNoCall permitted, List.nil_append] at start
    exact ⟨start, finalImage⟩

def HelperWrites (space a : Address) : Prop :=
  a = space + 72 ∨ ∃ i < 12, ∃ half : Word, (half = 0 ∨ half = 8) ∧
    a = Quic.RangeInsert.ARM64.rangeAddr space i + half

private theorem insertStoreAddress {base space : Address} {i : Nat} (bound : i < 12)
    {e : Quic.RangeInsert.ARM64.Event}
    (member : e ∈ Quic.RangeInsert.ARM64.iterationTrace base (Quic.RangeInsert.ARM64.rangeAddr space i))
    {a : Address} (store : (insertAccess e).write = some (a, 8)) :
    HelperWrites space a := by
  simp only [Quic.RangeInsert.ARM64.iterationTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [insertAccess, Quic.RangeInsert.ARM64.event] at store
  · exact Or.inr ⟨i, bound, 0, Or.inl rfl, store.symm.trans (BitVec.add_zero _).symm⟩
  · exact Or.inr ⟨i, bound, 8, Or.inr rfl, store.symm⟩

private theorem insertLoopWrites {base space : Address} (cursor fuel : Nat) (bound : cursor < 12)
    {e : Quic.RangeInsert.ARM64.Event}
    (member : e ∈ Quic.RangeInsert.ARM64.loopTrace base space cursor fuel)
    {a : Address} (store : (insertAccess e).write = some (a, 8)) :
    HelperWrites space a := by
  induction fuel generalizing cursor with
  | zero => simp [Quic.RangeInsert.ARM64.loopTrace] at member
  | succ f ih =>
    rcases List.mem_append.mp member with one | tail
    · exact insertStoreAddress bound one store
    · exact ih (cursor - 1) (by omega) tail

private theorem insertEntryNoWrite (base : Address) (s : State)
    (e : Quic.RangeInsert.ARM64.Event) (member : e ∈ Quic.RangeInsert.ARM64.entryTrace base s) :
    (insertAccess e).write = none := by
  unfold Quic.RangeInsert.ARM64.entryTrace at member
  by_cases countLarge : 12 < (Quic.RangeInsert.ARM64.entryCount s).toNat
  · simp only [if_pos countLarge, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [if_neg countLarge] at member
    by_cases indexLarge : (Quic.RangeInsert.ARM64.entryCount s).toNat <
        (Quic.RangeInsert.ARM64.entryIndex s).toNat
    · simp only [if_pos indexLarge, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [if_neg indexLarge] at member
      by_cases atLimit : (Quic.RangeInsert.ARM64.entryIndex s).toNat = 12
      · simp only [if_pos atLimit, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · rw [if_neg atLimit] at member
        by_cases belowLimit : (Quic.RangeInsert.ARM64.entryCount s).toNat < 12
        · simp only [if_pos belowLimit, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl <;> rfl
        · simp only [if_neg belowLimit, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl <;> rfl

private theorem insertExitWrites {base space : Address} {i : Nat} (bound : i < 12)
    {e : Quic.RangeInsert.ARM64.Event}
    (member : e ∈ Quic.RangeInsert.ARM64.exitTrace base (Quic.RangeInsert.ARM64.rangeAddr space i) space)
    {a : Address} (store : (insertAccess e).write = some (a, 8)) :
    HelperWrites space a := by
  simp only [Quic.RangeInsert.ARM64.exitTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [insertAccess, Quic.RangeInsert.ARM64.event] at store
  · exact Or.inr ⟨i, bound, 0, Or.inl rfl, store.symm.trans (BitVec.add_zero _).symm⟩
  · exact Or.inr ⟨i, bound, 8, Or.inr rfl, store.symm⟩
  · exact Or.inl store.symm

private theorem insertCursorBound (s : State) (ok : (Quic.RangeInsert.ARM64.entryCount s).toNat ≤ 12) :
    (Quic.RangeInsert.ARM64.adjustedCount s).toNat < 12 := by
  unfold Quic.RangeInsert.ARM64.adjustedCount
  split
  · assumption
  · rename_i h
    have eq : (Quic.RangeInsert.ARM64.entryCount s).toNat = 12 := by omega
    have w : Quic.RangeInsert.ARM64.entryCount s = 12#64 := BitVec.eq_of_toNat_eq eq
    rw [w]
    decide

theorem insertTraceWrites {base : Address} {s : State} {e : Quic.RangeInsert.ARM64.Event}
    (member : e ∈ Quic.RangeInsert.ARM64.callTrace base s)
    {a : Address} (store : (insertAccess e).write = some (a, 8)) :
    HelperWrites (Quic.RangeInsert.ARM64.w s 0) a := by
  unfold Quic.RangeInsert.ARM64.callTrace at member
  split at member
  · rename_i active
    rcases List.mem_append.mp member with prior | exit
    · rcases List.mem_append.mp prior with entry | loop
      · rw [insertEntryNoWrite _ _ _ entry] at store
        contradiction
      · exact insertLoopWrites _ _ (insertCursorBound s active.1) loop store
    · exact insertExitWrites active.2.2 exit store
  · rw [insertEntryNoWrite _ _ _ member] at store
    contradiction

private theorem removeLoopStores {base space : Address} (i fuel : Nat) (bound : i + fuel < 12)
    {e : Quic.RangeRemove.ARM64.Event}
    (member : e ∈ Quic.RangeRemove.ARM64.loopTrace base space i fuel)
    {a : Address} (store : (removeAccess e).write = some (a, 8)) :
    HelperWrites space a := by
  induction fuel generalizing i with
  | zero =>
    change e ∈ ([] : List Quic.RangeRemove.ARM64.Event) at member
    exact False.elim (List.not_mem_nil member)
  | succ f ih =>
    rcases List.mem_append.mp member with head | tail
    · have a₁ : Quic.RangeRemove.ARM64.rangeAddr space (i + 1) - 16 =
          Quic.RangeInsert.ARM64.rangeAddr space i := by
        unfold Quic.RangeRemove.ARM64.rangeAddr Quic.RangeInsert.ARM64.rangeAddr
        rw [show 16 * (i+1) = 16 * i + 16 by omega, BitVec.ofNat_add]
        bv_omega
      have a₂ : Quic.RangeRemove.ARM64.rangeAddr space (i + 1) - 8 =
          Quic.RangeInsert.ARM64.rangeAddr space i + 8 := by
        rw [← a₁]
        bv_omega
      simp only [Quic.RangeRemove.ARM64.iterationTrace, List.mem_cons, List.not_mem_nil, or_false] at head
      rcases head with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [removeAccess, Quic.RangeRemove.ARM64.event] at store
      · exact Or.inr ⟨i, by omega, 0, Or.inl rfl, store.symm.trans (a₁.trans (BitVec.add_zero _).symm)⟩
      · exact Or.inr ⟨i, by omega, 8, Or.inr rfl, store.symm.trans a₂⟩
    · exact ih (i+1) (by omega) tail

private theorem removeEntryNoWrite (base : Address) (s : State)
    (e : Quic.RangeRemove.ARM64.Event)
    (member : e ∈ Quic.RangeRemove.ARM64.entryTrace base s) : (removeAccess e).write = none := by
  unfold Quic.RangeRemove.ARM64.entryTrace at member
  by_cases countLarge : 12 < (Quic.RangeRemove.ARM64.count s).toNat
  · simp only [if_pos countLarge, Quic.RangeRemove.ARM64.preloadTrace, Quic.RangeRemove.ARM64.rejectTrace,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [if_neg countLarge] at member
    by_cases indexLarge : (Quic.RangeRemove.ARM64.count s).toNat ≤ (Quic.RangeRemove.ARM64.index s).toNat
    · simp only [if_pos indexLarge, Quic.RangeRemove.ARM64.preloadTrace, Quic.RangeRemove.ARM64.rejectTrace,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · simp only [if_neg indexLarge, Quic.RangeRemove.ARM64.preloadTrace,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem removeTraceWrites {base : Address} {s : State} {e : Quic.RangeRemove.ARM64.Event}
    (member : e ∈ Quic.RangeRemove.ARM64.callTrace base s)
    {a : Address} (store : (removeAccess e).write = some (a, 8)) :
    HelperWrites (s.readReg64 (.gpr 0)) a := by
  unfold Quic.RangeRemove.ARM64.callTrace at member
  dsimp only at member
  split at member
  · rename_i active
    rcases List.mem_append.mp member with prior | exit
    · rcases List.mem_append.mp prior with entry | loop
      · rw [removeEntryNoWrite _ _ _ entry] at store
        contradiction
      · have good := active.1
        have idx := active.2
        exact removeLoopStores _ _ (by omega) loop store
    · simp only [Quic.RangeRemove.ARM64.exitTrace, List.mem_cons, List.not_mem_nil, or_false] at exit
      rcases exit with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [removeAccess, Quic.RangeRemove.ARM64.event] at store
      exact Or.inl store.symm
  · rw [removeEntryNoWrite _ _ _ member] at store
    contradiction

theorem linkedInsertCall {os : OS} {l : Load os.profile} {b : Layout} {sp : Address}
    (g : Geometry l b sp) (s : State) (entry : Quic.RangeInsert.ARM64.CallEntry (Linked.insertEntry l) s) :
    let events := (Quic.RangeInsert.ARM64.callTrace (Linked.insertEntry l) s).map insertAccess
    ∃ t, Fragment l s events [] t ∧ events.length ≤ 122 ∧
      t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = .Running ∧
      t.readReg64 .x0 =
        (Quic.RangeInsert.status (Quic.RangeInsert.ARM64.entryCount s).toNat (Quic.RangeInsert.ARM64.entryIndex s).toNat).toBitVec ∧
      t.mem = Quic.RangeInsert.ARM64.callMemory s ∧
      (∀ reg : BitVec 5, 9 ≤ reg.toNat → t.regs.read reg = s.regs.read reg) := by
  have image : HasImage (Linked.insertEntry l) (Linked.insertCode os.profile) s.mem := by
    cases os <;> exact entry.image
  obtain ⟨t, traced, len, pc, stack, live, status, memory, regs⟩ :=
    Quic.RangeInsert.ARM64.call _ _ entry
  have bytes : (Linked.insertCode os.profile).bytes.length = 128 := by cases os <;> decide
  have apart (e : Quic.RangeInsert.ARM64.Event)
      (member : e ∈ Quic.RangeInsert.ARM64.callTrace (Linked.insertEntry l) s)
      (a : Address) (write : (insertAccess e).write = some (a, 8))
      (i : Nat) (hi : i < (Linked.insertCode os.profile).bytes.length) (j : Nat) (hj : j < 8) :
      addr (Linked.insertEntry l) i ≠ addr a j := by
    rw [bytes] at hi
    rcases insertTraceWrites member write with h | ⟨slot, small, half, one, h⟩
    · rw [h]
      exact (entry.countApart j hj i hi).symm
    · rw [h]
      exact ((entry.endpoints slot small half one).2.2 j hj i hi).symm
  have run := (insertTraceFragment g traced image apart).1
  exact ⟨t, run, by simpa only [List.length_map] using len, pc, stack, live, status, memory, regs⟩

theorem linkedRemoveCall {os : OS} {l : Load os.profile} {b : Layout} {sp : Address}
    (g : Geometry l b sp) (s : State) (entry : Quic.RangeRemove.ARM64.CallEntry (Linked.removeEntry l) s) :
    let events := (Quic.RangeRemove.ARM64.callTrace (Linked.removeEntry l) s).map removeAccess
    ∃ t, Fragment l s events [] t ∧ events.length ≤ 124 ∧
      t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = .Running ∧
      t.readReg64 .x0 =
        (Quic.RangeRemove.status (Quic.RangeRemove.ARM64.count s).toNat (Quic.RangeRemove.ARM64.index s).toNat).toBitVec ∧
      t.mem = Quic.RangeRemove.ARM64.callMemory s ∧
      (∀ reg : BitVec 5, 8 ≤ reg.toNat → t.regs.read reg = s.regs.read reg) := by
  have image : HasImage (Linked.removeEntry l) (Linked.removeCode os.profile) s.mem := by
    cases os <;> exact entry.image
  obtain ⟨t, traced, pc, stack, live, status, memory, regs⟩ :=
    Quic.RangeRemove.ARM64.call_traced _ _ entry
  have bytes : (Linked.removeCode os.profile).bytes.length = 92 := by cases os <;> decide
  have apart (e : Quic.RangeRemove.ARM64.Event)
      (member : e ∈ Quic.RangeRemove.ARM64.callTrace (Linked.removeEntry l) s)
      (a : Address) (write : (removeAccess e).write = some (a, 8))
      (i : Nat) (hi : i < (Linked.removeCode os.profile).bytes.length) (j : Nat) (hj : j < 8) :
      addr (Linked.removeEntry l) i ≠ addr a j := by
    rw [bytes] at hi
    rcases removeTraceWrites member write with h | ⟨slot, small, half, one, h⟩
    · rw [h]
      exact (entry.countApart j hj i hi).symm
    · rw [h]
      exact ((entry.endpoints slot small half one).2.2 j hj i hi).symm
  have run := (removeTraceFragment g traced image apart).1
  have len := Quic.RangeRemove.ARM64.trace_length (Linked.removeEntry l) s
  exact ⟨t, run, by simpa only [List.length_map] using (len.1 ▸ len.2), pc, stack, live, status, memory, regs⟩

end Quic.RecvPN.ARM64
