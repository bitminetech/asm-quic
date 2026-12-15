import Proofs.QuicActionX86_64Trace

namespace Quic.Action.X86_64
open X86 Quic.Baseline Registered Quic.Put24.Contract
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def HasImage (base : Address) (m : Mem) : Prop :=
  ∀ i < imageX86.length, m.read (address base i) = imageX86[i]!.toBitVec

structure Ready (k : Registered.Public) (s : Cpu) : Prop where
  live : s.ms = none
  image : HasImage k.entry s.mem
  stack : s.regs.rsp = k.stack
  ret : s.mem.readSize .q k.stack = k.returnPC

structure Scope (k : Registered.Public) : Prop where
  valid : (k.code imageX86).Valid
  separate : ¬ (k.code imageX86).Contains k.returnPC
  canonicalPC : ∀ i < imageX86.length, canonical (address k.entry i) = true
  canonicalRet : canonical k.returnPC = true

theorem scope {os : OS} {l : Load os.profile} {s : Input} (h : Entry os l s) :
    Scope (key (os := os) l s) :=
  ⟨h.geometry.codeValid, h.geometry.separateReturn, fun i hi => (h.image i hi).2.2, h.returnCanonical⟩

theorem ready {os : OS} {l : Load os.profile} {s : Input} (h : Entry os l s) :
    Ready (key (os := os) l s) s.cpu := ⟨h.active, fun i hi => (h.image i hi).1, rfl, h.returnRead⟩

inductive Walk (k : Registered.Public) : List InstructionEvent → Cpu → Cpu → Prop where
  | done (s : Cpu) : Walk k [] s s
  | next {s t : Cpu} {es : List InstructionEvent} {i : Instr}
      (inside : s.rip ≠ k.returnPC) (live : s.ms = none)
      (loaded : fetch k.entry s = some i)
      (span : Fits (k.code imageX86) ⟨.fetch, s.rip, i.len⟩)
      (tail : Walk k es (step i s) t) : Walk k (observe i s :: es) s t

variable {k : Registered.Public} {s t u : Cpu} {es fs : List InstructionEvent}

theorem Walk.append (h : Walk k es s t) (j : Walk k fs t u) : Walk k (es ++ fs) s u := by
  induction h with
  | done => exact j
  | next inside live loaded span _ ih => exact .next inside live loaded span (ih j)

theorem observed (i : Instr) (s : Cpu) :
    (observe i s).pc = s.rip ∧ (observe i s).width = i.len := by
  unfold observe
  split <;> exact ⟨rfl, rfl⟩

theorem Walk.code (h : Walk k es s t) :
    ∀ e ∈ es, Fits (k.code imageX86) ⟨.fetch, e.pc, e.width⟩ := by
  induction h with
  | done => simp
  | @next s t es i _ _ _ span _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · rw [(observed i s).1, (observed i s).2]
      exact span
    · exact ih e h

theorem single (sc : Scope k) (rd : Ready k s) (n : Nat) (mem : n ∈ offsets)
    (pc : s.rip = address k.entry n) {e : InstructionEvent}
    (obs : observe (op n) s = e) (stepEq : step (op n) s = t) : Walk k [e] s t := by
  obtain ⟨bound, pos, len, code⟩ := decoded n mem
  have small : n < imageX86.length := by omega
  have tiny : n < 2^64 := by change n < 84 at small; omega
  have f : fetch k.entry s = some (op n) := by
    have off : (s.rip - k.entry).toNat = n := by
      rw [pc, address, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt tiny]
    unfold fetch
    rw [off]
    refine Eq.trans (congrArg decode ?_) code
    apply List.map_congr_left
    intro j hj
    have h : j < width n := List.mem_range.mp hj
    rw [pc, address_assoc, rd.image _ (by omega)]
  have ins : s.rip ≠ k.returnPC := by
    intro eq
    apply sc.separate
    rw [← eq, pc]
    exact addressIn sc.valid small
  rw [← obs, ← stepEq]
  apply Walk.next ins rd.live f _ (.done _)
  rw [pc, len]
  exact fitsAddress sc.valid pos bound

theorem accessByte {r : Region} {a : Address} {w j : Nat} {tag : Access}
    (v : r.Valid) (h : Fits r ⟨tag, a, w⟩) (hj : j < w) : r.Contains (address a j) := by
  change r.base.toNat ≤ a.toNat ∧ a.toNat + w ≤ r.base.toNat + r.size at h
  unfold Region.Valid at v
  unfold Region.Contains
  rw [addressNat (by omega)]
  omega

theorem Walk.finish {x : Input} {os : OS} {l : Load os.profile}
    (entry : Entry os l x) (h : Walk (key (os := os) l x) es s t)
    (pc : t.rip = continuation l) (alive : t.ms = none)
    (rs : ∀ e ∈ es, ∀ a w, e.read = some (a,w) → ∀ j < w, x.readable (address a j))
    (ws : ∀ e ∈ es, ∀ a w, e.write = some (a,w) → ∀ j < w, x.writable (address a j)) :
    Executes l.actualEntry (continuation l) x es s t := by
  induction h with
  | done => exact .returned pc alive
  | @next s t es i inside live loaded span _ ih =>
    apply Executes.next inside live loaded
    · intro j hj
      have h := accessByte entry.geometry.codeValid span hj
      obtain ⟨v, hv, eq⟩ := inBounds entry.geometry.codeValid h
      rw [eq]
      exact (entry.image v hv).2.1
    · exact ⟨rs _ (by simp), ws _ (by simp)⟩
    · exact ih pc alive (fun e he => rs e (List.mem_cons_of_mem _ he))
        (fun e he => ws e (List.mem_cons_of_mem _ he))

theorem permitted {x : Input} {os : OS} {l : Load os.profile} (h : Entry os l x)
    (run : Walk (key (os := os) l x) (traceAt (key (os := os) l x)) x.cpu t)
    (pc : t.rip = continuation l) (alive : t.ms = none) :
    Executes l.actualEntry (continuation l) x (traceAt (key (os := os) l x)) x.cpu t := by
  apply run.finish h pc alive
  · intro e he a w hread j hj
    have access := expectedReads_fit h.geometry (a,w)
      (by rw [← traceReads]; exact List.mem_filterMap.mpr ⟨e,he,hread⟩)
    rcases access with h₁ | h₂ | h₃
    · exact (h.readsAllowed _ (by simp) _ (accessByte h.geometry.listValid h₁ hj)).1
    · exact (h.readsAllowed _ (by simp) _ (accessByte h.geometry.inputValid h₂ hj)).1
    · exact (h.readsAllowed _ (by simp) _ (accessByte h.geometry.stackValid h₃ hj)).1
  · intro e he a w hw j hj
    have access := expectedWrites_fit h.geometry (a,w)
      (by rw [← traceWrites os h.geometry]; exact List.mem_filterMap.mpr ⟨e,he,hw⟩)
    rcases access with h₁ | h₂
    · exact (h.writesAllowed _ (by simp) _ (accessByte h.geometry.listValid h₁ hj)).1
    · exact (h.writesAllowed _ (by simp) _ (accessByte h.geometry.resultValid h₂ hj)).1

theorem Executes.unique {base target : Address} {x : Input}
    (a : Executes base target x es s t) (b : Executes base target x fs s u) :
    es = fs ∧ t = u := by
  induction a generalizing fs u with
  | returned pc =>
    cases b with
    | returned => exact ⟨rfl, rfl⟩
    | next inside => exact (inside pc).elim
  | next inside _ loaded _ _ _ ih =>
    cases b with
    | returned pc => exact (inside pc).elim
    | next _ _ loaded' _ _ tail =>
      cases Option.some.inj (loaded.symm.trans loaded')
      obtain ⟨rfl, rfl⟩ := ih tail
      exact ⟨rfl, rfl⟩

end Quic.Action.X86_64
