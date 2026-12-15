import Proofs.QuicDropSpaceRecordsARM64Permissions

namespace Quic.DropSpaceRecords.ARM64
open Arm64 Registered
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Quic.SetLossTimer.RFC9002 (Prefix)
open Quic.SetLossTimer.RFC9002.ARM64 (Until advance plainProgram)

private theorem neutral (p : Word) (ws : List (BitVec 32)) (s : State) :
    (Program.ofWords p ws).fetchMem s.mem s.pc = plainProgram.fetchMem s.mem s.pc := by
  simp [plainProgram,Program.ofWords,Program.fetchMem,Program.externAt?,Program.hookAtOff?]

private theorem apartPC {base ret : Word} {n : Nat} (h : n ≤ (ret - base).toNat)
    (i : Nat) (hi : 4*i < n) : addr base i ≠ ret := by
  intro eq
  subst ret
  rw [addr,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat] at h
  omega

variable {s t : State} {base ret : Word}

private theorem scalarPrefix {es : List Event} (h : 252 ≤ (ret-base).toNat)
    (f : Fetched s es t) (inside : ∀ e ∈ es, InBody base e) : Until ret s t := by
  induction f with
  | done => exact .done _
  | @step s t i tail live load rest ih =>
    have next := inside (.fetch s.pc) (by simp [observe])
    change (s.pc-base).toNat < 252 at next
    refine .next (fun eq => by change s.pc = ret at eq;rw [eq] at next;omega) ?_
      (ih (fun e he => inside e (List.mem_append_right _ he)))
    change plainProgram.fetchMem s.mem s.pc = some i at load
    unfold advance
    rw [load]
    rfl

open Quic.RecordAt.ARM64 in
private theorem recordPrefix (h : 48 ≤ (ret-base).toNat) (e : EqualEntry base s) :
    Until ret s (executeDecoded base s) := by
  have steps (n : Nat) (hn : n ≤ 12) : Until ret s (executePrefix base s n) := by
    induction n with
    | zero => exact .done _
    | succ n ih =>
      let i : Fin Quic.RecordAt.ARM64.words.length := ⟨n,hn⟩
      let cur := executePrefix base s n
      obtain ⟨text,_,pc,_⟩ := prefixFacts base s e i
      have load := fetch_instruction text i
      rw [← pc] at load
      unfold Quic.RecordAt.ARM64.program at load
      rw [neutral] at load
      refine Prefix.trans (ih (by omega)) (.next ?_ ?_ (.done _))
      · change cur.pc ≠ ret
        rw [show cur.pc = addr base n from pc]
        exact apartPC h _ (by omega)
      · have split : executePrefix base s (n+1) =
            (Quic.RecordAt.ARM64.program base).evalInst (instructions[n]'hn) cur := by
          unfold executePrefix
          rw [List.take_succ_eq_append_getElem hn,List.foldl_append]
          rfl
        rw [split]
        unfold advance
        rw [load]
        rfl
  exact steps 12 (by decide)

private def Clear (ret : Word) (es : List Quic.RingTidy.ARM64.TraceEvent) :=
  ∀ e ∈ es, e.1 ≠ ret

private theorem cons : Clear ret (e :: es) ↔ e.1 ≠ ret ∧ Clear ret es := by simp [Clear]

private theorem cat : Clear ret (es ++ fs) ↔ Clear ret es ∧ Clear ret fs := by
  constructor
  · exact fun h => ⟨fun e m => h e (List.mem_append_left _ m),fun e m => h e (List.mem_append_right _ m)⟩
  · exact fun ⟨a,b⟩ e m => (List.mem_append.mp m).elim (a e) (b e)

private theorem spacePrefix {es : List Quic.Rd8.TraceEvent}
    (f : Quic.Rd8.ARM64.Fetched (Quic.Space.ARM64.program base) s es t)
    (clear : Clear ret es) : Until ret s t := by
  induction f with
  | done => exact .done _
  | next live load rest ih =>
    obtain ⟨head,tail⟩ := cons.mp clear
    unfold Quic.Space.ARM64.program at load
    rw [neutral] at load
    refine .next head ?_ (ih tail)
    unfold advance
    rw [load]
    rfl

private theorem tidyPrefix {es : List Quic.RingTidy.ARM64.TraceEvent}
    (f : Quic.RingTidy.ARM64.Fetched (Quic.RingTidy.ARM64.program base) es s t)
    (clear : Clear ret es) : Until ret s t := by
  induction f with
  | done => exact .done _
  | next live load effect rest ih =>
    obtain ⟨head,tail⟩ := cons.mp clear
    unfold Quic.RingTidy.ARM64.program at load
    rw [neutral] at load
    refine .next head ?_ (ih tail)
    unfold advance
    rw [load,← effect]
    rfl

open Quic.RingTidy.ARM64 in
private theorem scanClear (h : 72 ≤ (ret-base).toNat) (p : Nat → Word) (live : Nat → Bool)
    (cap j n : Nat) : Clear ret (scanTrace base p live cap j n) := by
  have away (i : Nat) (ok : 4*i < 72) : atSite base i ≠ ret := apartPC h i ok
  have nil : Clear ret [] := by simp [Clear]
  induction n generalizing j with
  | zero => exact cons.mpr ⟨away 3 (by decide),nil⟩
  | succ n ih =>
    rw [scanTrace]
    split <;> simp (disch := decide) only [retireTrace,List.map_cons,List.map_nil,
      cat,cons,away,nil,ih,ne_eq,not_false_eq_true,and_self]

theorem Route.until {os : OS} (c : Call os) {es : List Event}
    (f : Route c.a.b s es t) : Until c.a.b.ret s t := by
  have away (r : Region) (mem : Text c.a.b r) := (c.protectedText r mem).2.2.2
  induction f with
  | scalar run inside => exact scalarPrefix (away (caller _) (by simp [Text])) run inside
  | record e _ _ _ => exact recordPrefix (away (lookupText c.a.b) (by simp [Text])) e
  | space e x y sp lr run pc =>
    have outside := apartPC (away (spaceText c.a.b) (by simp [Text]))
    apply spacePrefix run
    simp only [Quic.SetLossTimer.ARM64.spaceTrace,cons]
    exact ⟨by simpa [addr,spaceText] using outside 0 (by simp [spaceText,tidyText]),outside 1 (by simp [spaceText,tidyText]),
      outside 2 (by simp [spaceText,tidyText]),outside 3 (by simp [spaceText,tidyText]),outside 4 (by simp [spaceText,tidyText]),outside 5 (by simp [spaceText,tidyText]),
      outside 6 (by simp [spaceText,tidyText]),by simp [Clear]⟩
  | tidy e lr run pc =>
    have outside := apartPC (away (tidyText c.a.b) (by simp [Text]))
    apply tidyPrefix run
    simp only [Quic.RingTidy.ARM64.publicTrace,Quic.RingTidy.ARM64.finishTrace,cat,cons]
    exact ⟨⟨by simpa [addr,tidyText] using outside 0 (by simp [spaceText,tidyText]),outside 1 (by simp [spaceText,tidyText]),
      outside 2 (by simp [spaceText,tidyText]),by simp [Clear]⟩,scanClear (away (tidyText c.a.b) (by simp [Text])) _ _ _ _ _,
      outside 14 (by simp [spaceText,tidyText]),outside 15 (by simp [spaceText,tidyText]),outside 16 (by simp [spaceText,tidyText]),outside 17 (by simp [spaceText,tidyText]),
      by simp [Clear]⟩
  | append _ _ ih jh => exact Prefix.trans ih jh

end Quic.DropSpaceRecords.ARM64
