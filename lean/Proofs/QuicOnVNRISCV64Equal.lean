import Proofs.QuicOnVNRISCV64Setup
import Proofs.QuicOnVNRISCV64Run

noncomputable section
namespace Quic.OnVN.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load Fits Access)

def finishTrace (base : Word) : List Observation := [event base 132 2, event base 134 2]

def publicTrace (k : Public) : List Observation :=
  setupSchedule k ++ (if setupPass k then
    scanSchedule k.entry k.versions k.bytes ++ (if containsOne k.bytes then [] else commitTrace k)
    else []) ++ finishTrace k.entry

theorem abandonPublic (l : Load .linuxRV) (s : State) :
    abandons (key l s).bytes (readConnection (read s) (key l s).conn) =
      (setupPass (key l s) && !containsOne (key l s).bytes) := by
  simp [abandons, setupPass, eligible, key]

theorem expectedWrites (l : Load .linuxRV) (s : State) :
    referenceWrites (key l s).bytes (readConnection (read s) (key l s).conn) =
      if setupPass (key l s) && !containsOne (key l s).bytes then
        commitFields (readConnection (read s) (key l s).conn).flags else [] := by
  rw [referenceWrites_eq, abandonPublic]
  rfl

theorem functional {l : Load .linuxRV} {s : State} (entry : Loaded l s) :
    ∃ t, Steps l.actualEntry (returnAddress l) s (publicTrace (key l s)) t ∧
      t.cpu.mem = machine.expectedMemory l s ∧
      machine.returned l s t ∧ machine.status t = 0 := by
  let k := key l s
  have writes : machine.expectedMemory l s = applyWrites s
      (if setupPass k && !containsOne k.bytes then commitFields (readConnection (read s) k.conn).flags else []) := by
    unfold Machine.expectedMemory
    exact congrArg (applyWrites s) (expectedWrites l s)
  have init := setup entry
  change Nonempty (Setup entry (setupPass k)) at init
  cases pass : setupPass k
  · rw [pass] at init
    obtain ⟨ready⟩ := init
    obtain ⟨out, run, mem, status, pc, protectedFrame, controls, layout⟩ := ready.cursor.finish entry
    have path := ready.path.steps run
    refine ⟨out, ?_, ?_, ⟨pc, protectedFrame.1, controls.trans ready.nonreg, layout⟩, status⟩
    · simpa [publicTrace, finishTrace, k, pass, keyEntry] using path
    · simpa [writes, pass, applyWrites] using mem.trans ready.mem
  · rw [pass] at init
    obtain ⟨ready⟩ := init
    have tests := (setupPass_spec k).mp pass
    have arg : G.a0.get ready.cursor.cpu = atOffset k.versions 0 := by simpa [atOffset] using ready.versions
    have scanReady := scan entry ready.cursor 0 k.bytes.length (by change 0 + k.bytes.length ≤ k.bytes.length; simp)
      (Nat.pos_of_ne_zero tests.1) tests.2.1 arg ready.count ready.mem
    have w : scanWire s (atOffset k.versions 0) k.bytes.length = k.bytes := by
      have base : atOffset k.versions 0 = k.versions := by simp [atOffset]
      rw [base]
      change wireBytes (wireByte s) k.versions k.bytes.length = k.bytes
      rw [keyWireLength]
      rfl
    dsimp only at scanReady
    rw [w] at scanReady
    cases hit : containsOne k.bytes
    · rw [hit] at scanReady
      obtain ⟨scanned⟩ := scanReady
      have updated := scanned.cursor.commit entry (scanned.a1.trans ready.connArg)
        (scanned.a3.trans (ready.flags rfl)) (scanned.mem.trans ready.mem)
      obtain ⟨last, commitPath, finalMem, finalPreserved⟩ := updated
      obtain ⟨out, run, mem, status, pc, protectedFrame, controls, layout⟩ := last.finish entry
      have path := ready.path.steps (scanned.path.steps (commitPath.steps run))
      refine ⟨out, ?_, ?_, ⟨pc, protectedFrame.1,
        controls.trans (finalPreserved.trans (scanned.nonreg ready.nonreg)), layout⟩, status⟩
      · simpa [publicTrace, finishTrace, k, pass, hit, atOffset, List.append_assoc] using path
      · simpa [writes, pass, hit] using mem.trans finalMem
    · rw [hit] at scanReady
      obtain ⟨scanned⟩ := scanReady
      obtain ⟨out, run, mem, status, pc, protectedFrame, controls, layout⟩ := scanned.cursor.finish entry
      have path := ready.path.steps (scanned.path.steps run)
      refine ⟨out, ?_, ?_, ⟨pc, protectedFrame.1, controls.trans (scanned.nonreg ready.nonreg), layout⟩, status⟩
      · simpa [publicTrace, finishTrace, k, pass, hit, atOffset, List.append_assoc] using path
      · simpa [writes, pass, hit, applyWrites] using mem.trans (scanned.mem.trans ready.mem)

private theorem siteInject (base : Word) {i j : Nat} (hi : i ∈ offsets) (hj : j ∈ offsets)
    (eq : atOffset base i = atOffset base j) : i = j := by
  have bound : ∀ i ∈ offsets, i < 136 := by
    have all : offsets.all (fun i => decide (i < 136)) = true := by decide +kernel
    exact fun i hi => of_decide_eq_true (List.all_eq_true.mp all _ hi)
  have h := congrArg (fun w : Word => -base + w) eq
  simp only [atOffset, ← BitVec.add_assoc, BitVec.add_left_neg, BitVec.zero_add] at h
  have hn := congrArg BitVec.toNat h
  simpa [Nat.mod_eq_of_lt (by have := bound i hi; omega : i < 2^64),
    Nat.mod_eq_of_lt (by have := bound j hj; omega : j < 2^64)] using hn

theorem deterministic (a : Steps base resume s xs t) (b : Steps base resume s ys u) :
    xs = ys ∧ t = u := by
  induction a generalizing ys u with
  | returned _ reached =>
    cases b with
    | returned => exact ⟨rfl, rfl⟩
    | step _ pc away => exact (away (Option.some.inj (pc.symm.trans reached))).elim
  | step hi here away fetched moved _ ih =>
    cases b with
    | returned _ reached => exact (away (Option.some.inj (here.symm.trans reached))).elim
    | step hj pc _ fetched' moved' rest =>
      cases siteInject base hi hj (Option.some.inj (here.symm.trans pc))
      cases Option.some.inj (EStateM.Result.ok.inj (fetched.symm.trans fetched')).1
      cases (EStateM.Result.ok.inj (moved.symm.trans moved')).2
      obtain ⟨rfl, rfl⟩ := ih rest
      exact ⟨rfl, rfl⟩

theorem allResults {l : Load .linuxRV} {s : State} (entry : Loaded l s)
    (run : Steps l.actualEntry (returnAddress l) s ev t) :
    ev = publicTrace (key l s) ∧ t.cpu.mem = machine.expectedMemory l s ∧
      machine.returned l s t ∧ machine.status t = 0 := by
  obtain ⟨_, path, result⟩ := functional entry
  obtain ⟨rfl, rfl⟩ := deterministic run path
  exact ⟨rfl, result⟩


private theorem inRegion {r : Region} (v : r.Valid) (i n : Nat) (positive : 0 < n)
    (bound : i+n ≤ r.size) (kind : Access) : Fits r ⟨kind, atOffset r.base i, n⟩ := by
  have valid : r.base.toNat + r.size ≤ 2^64 := v
  have address : (atOffset r.base i).toNat = r.base.toNat + i := by
    simp [atOffset, BitVec.toNat_add, Nat.mod_eq_of_lt (show i < 2^64 by omega),
      Nat.mod_eq_of_lt (show r.base.toNat + i < 2^64 by omega)]
  unfold Fits
  dsimp
  rw [address]
  omega

private theorem addressSum (base : Word) (i j : Nat) :
    atOffset (atOffset base i) j = atOffset base (i+j) := by
  simp [atOffset, BitVec.ofNat_add, BitVec.add_assoc]

private theorem eventSafe {k : Public} (geom : Geometry .linuxRV k)
    (i n : Nat) (hn : 0 < n) (bound : i + max 4 n ≤ 138)
    (r w : Option (Word × Nat))
    (read : ∀ a len, r = some (a,len) →
      Fits (versionsRegion k) ⟨.read,a,len⟩ ∨ Fits (conn k) ⟨.read,a,len⟩ ∨
      Fits (extent k) ⟨.read,a,len⟩ ∨ Fits (stack .linuxRV k) ⟨.read,a,len⟩)
    (write : ∀ a len, w = some (a,len) → Fits (conn k) ⟨.write,a,len⟩) :
    Safe .linuxRV k (event k.entry i n r w) := by
  have val : (code .linuxRV k).Valid := geom.valid _ (by simp [sharedLoans])
  by_cases aligned : (atOffset k.entry i).toNat % 4 = 0
  · refine ⟨rfl, by simp [event, aligned], ?_, read, write⟩
    simpa [event, aligned] using inRegion val i 4 (by decide) (by
      change i+4 ≤ 138
      omega) .fetch
  · refine ⟨rfl, by simpa [event, aligned] using hn, ?_, read, write⟩
    simpa [event, aligned] using inRegion val i n hn (by
      change i+n ≤ 138
      omega) .fetch

private theorem plainSafe {k : Public} (geom : Geometry .linuxRV k)
    (i n : Nat) (hn : 0 < n) (bound : i + max 4 n ≤ 138) :
    Safe .linuxRV k (event k.entry i n) :=
  eventSafe geom i n hn bound none none (by simp) (by simp)

private theorem connReadSafe {k : Public} (geom : Geometry .linuxRV k)
    (i n off : Nat) (hn : 0 < n) (bound : i + max 4 n ≤ 138) (field : off+8 ≤ connectionSize) :
    Safe .linuxRV k (scanEvent k.entry i n (some (atOffset k.conn off, 8))) := by
  apply eventSafe geom i n hn bound _ none _ (by simp)
  intro a len eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  exact Or.inr (Or.inl (inRegion (geom.valid _ List.mem_cons_self) off 8 (by decide) field .read))

private theorem connWriteSafe {k : Public} (geom : Geometry .linuxRV k)
    (i n off : Nat) (hn : 0 < n) (bound : i + max 4 n ≤ 138) (field : off+8 ≤ connectionSize) :
    Safe .linuxRV k (event k.entry i n none (some (atOffset k.conn off, 8))) := by
  apply eventSafe geom i n hn bound none _ (by simp)
  intro a len eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  exact inRegion (geom.valid _ List.mem_cons_self) off 8 (by decide) field .write

private theorem extentReadSafe {k : Public} (geom : Geometry .linuxRV k) :
    Safe .linuxRV k (scanEvent k.entry 0 2 (some (k.extent,8))) := by
  apply eventSafe geom 0 2 (by decide) (by decide) _ none _ (by simp)
  intro a len eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  have v : (extent k).Valid := geom.valid _ (by simp [sharedLoans])
  exact Or.inr (Or.inr (Or.inl (by simpa [extent, atOffset] using (inRegion v 0 8 (by decide) (by change 0+8 ≤ 8; decide) .read))))

private theorem byteReadSafe {k : Public} (geom : Geometry .linuxRV k)
    (i off j : Nat) (bound : i+4 ≤ 138) (fit : off+j+1 ≤ k.bytes.length) :
    Safe .linuxRV k (scanEvent k.entry i 4 (some (atOffset (atOffset k.versions off) j, 1))) := by
  apply eventSafe geom i 4 (by decide) (by simpa using bound) _ none _ (by simp)
  intro a len eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  have v : (versionsRegion k).Valid := geom.valid _ (by simp [sharedLoans])
  rw [addressSum]
  exact Or.inl (inRegion v _ _ (by decide) fit .read)

private theorem setupSafe {k : Public} (geom : Geometry .linuxRV k) (e : Observation)
    (mem : e ∈ setupSchedule k) : Safe .linuxRV k e := by
  unfold setupSchedule at mem
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with (rfl | rfl) | mem
  · exact extentReadSafe geom
  · exact plainSafe geom 2 2 (by decide) (by decide)
  split at mem
  · simp at mem
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with (rfl | rfl) | mem
  · exact plainSafe geom 4 4 (by decide) (by decide)
  · exact plainSafe geom 8 4 (by decide) (by decide)
  split at mem
  · simp at mem
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with (rfl | rfl) | mem
  · exact connReadSafe geom 12 4 16 (by decide) (by decide) (by decide)
  · exact plainSafe geom 16 4 (by decide) (by decide)
  split at mem
  · simp at mem
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with (rfl | rfl | rfl) | mem
  · exact connReadSafe geom 20 4 8 (by decide) (by decide) (by decide)
  · exact plainSafe geom 24 2 (by decide) (by decide)
  · exact plainSafe geom 26 4 (by decide) (by decide)
  split at mem
  · simp at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact connReadSafe geom 30 2 72 (by decide) (by decide) (by decide)
  · exact plainSafe geom 32 4 (by decide) (by decide)
  · exact plainSafe geom 36 4 (by decide) (by decide)
  · exact plainSafe geom 40 4 (by decide) (by decide)

private theorem commitSafe {k : Public} (geom : Geometry .linuxRV k) (e : Observation)
    (mem : e ∈ commitTrace k) : Safe .linuxRV k e := by
  simp only [commitTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact plainSafe geom 84 4 (by decide) (by decide)
  · exact plainSafe geom 88 4 (by decide) (by decide)
  · exact connWriteSafe geom 92 2 72 (by decide) (by decide) (by decide)
  · exact plainSafe geom 94 2 (by decide) (by decide)
  · exact connWriteSafe geom 96 4 8 (by decide) (by decide) (by decide)
  · exact connWriteSafe geom 100 4 80 (by decide) (by decide) (by decide)
  · exact plainSafe geom 104 2 (by decide) (by decide)
  · exact connWriteSafe geom 106 4 88 (by decide) (by decide) (by decide)
  · exact plainSafe geom 110 4 (by decide) (by decide)
  · exact connWriteSafe geom 114 4 2296 (by decide) (by decide) (by decide)
  · exact plainSafe geom 118 2 (by decide) (by decide)
  · exact connWriteSafe geom 120 4 2304 (by decide) (by decide) (by decide)
  · exact connWriteSafe geom 124 4 2336 (by decide) (by decide) (by decide)
  · exact connWriteSafe geom 128 4 2344 (by decide) (by decide) (by decide)

private theorem scanSafe {k : Public} (geom : Geometry .linuxRV k) (wire : List UInt8) (off : Nat)
    (bound : off + wire.length ≤ k.bytes.length) (e : Observation)
    (mem : e ∈ scanSchedule k.entry (atOffset k.versions off) wire) : Safe .linuxRV k e := by
  match wire with
  | [] | [_] | [_,_] | [_,_,_] => simp [scanSchedule] at mem
  | a :: b :: c :: d :: rest =>
    simp only [scanSchedule, List.mem_append] at mem
    have enough : off+4 ≤ k.bytes.length := by simp at bound; omega
    rcases mem with (head | branch) | tail
    · simp only [scanBodyTrace, List.mem_cons, List.not_mem_nil, or_false] at head
      rcases head with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [atOffset] using byteReadSafe geom 44 off 0 (by decide) (by omega)
      · exact byteReadSafe geom 48 off 1 (by decide) (by omega)
      · exact byteReadSafe geom 52 off 2 (by decide) (by omega)
      · exact byteReadSafe geom 56 off 3 (by decide) (by omega)
      · exact plainSafe geom 60 4 (by decide) (by decide)
      · exact plainSafe geom 64 4 (by decide) (by decide)
      · exact plainSafe geom 68 2 (by decide) (by decide)
      · exact plainSafe geom 70 4 (by decide) (by decide)
    · simp only [branchTrace, List.mem_singleton] at branch
      subst e
      exact plainSafe geom 74 4 (by decide) (by decide)
    · split at tail
      · simp at tail
      · rw [List.mem_append, addressSum] at tail
        rcases tail with tail | tail
        · simp only [scanTailTrace, List.mem_cons, List.not_mem_nil, or_false] at tail
          rcases tail with rfl | rfl | rfl
          · exact plainSafe geom 78 2 (by decide) (by decide)
          · exact plainSafe geom 80 2 (by decide) (by decide)
          · exact plainSafe geom 82 2 (by decide) (by decide)
        · exact scanSafe geom rest (off+4) (by simp at bound; omega) e tail
termination_by wire.length

private theorem publicSafe {k : Public} (geom : Geometry .linuxRV k) (e : Observation)
    (mem : e ∈ publicTrace k) : Safe .linuxRV k e := by
  simp only [publicTrace, List.mem_append] at mem
  rcases mem with (setup | body) | finish
  · exact setupSafe geom e setup
  · split at body
    · rw [List.mem_append] at body
      rcases body with body | commit
      · apply scanSafe geom k.bytes 0 (by simp) e
        simpa [atOffset] using body
      · split at commit
        · simp at commit
        · exact commitSafe geom e commit
    · simp at body
  · simp only [finishTrace, List.mem_cons, List.not_mem_nil, or_false] at finish
    rcases finish with rfl | rfl
    · exact plainSafe geom 132 2 (by decide) (by decide)
    · exact plainSafe geom 134 2 (by decide) (by decide)

private theorem setupLength (k : Public) : (setupSchedule k).length ≤ 13 := by
  by_cases empty : k.bytes.isEmpty = true <;> by_cases incomplete : k.bytes.length % 4 ≠ 0 <;>
    by_cases role : k.role = 0#64 <;> by_cases state : k.state = 1#64 <;>
    simp [setupSchedule, empty, incomplete, role, state]

private theorem scanLength (base ptr : Word) (wire : List UInt8) :
    (scanSchedule base ptr wire).length ≤ 12 * wire.length / 4 := by
  match wire with
  | [] | [_] | [_,_] | [_,_,_] => simp [scanSchedule]
  | a :: b :: c :: d :: rest =>
    have ih := scanLength base (atOffset ptr 4) rest
    simp only [scanSchedule, List.length_append, List.length_cons, scanBodyTrace, branchTrace,
      scanTailTrace, List.length_nil]
    split <;> simp_all <;> omega
termination_by wire.length

private theorem publicLength (k : Public) :
    (publicTrace k).length ≤ 40 + 12 * k.bytes.length / 4 := by
  have setup := setupLength k
  have scan := scanLength k.entry k.versions k.bytes
  unfold publicTrace
  simp only [List.length_append, finishTrace, List.length_cons, List.length_nil]
  split
  · simp only [List.length_append]
    split <;> simp [commitTrace] <;> omega
  · simp
    omega

theorem linux_equal : LinuxEqual := by
  let m := machine
  have status : m.Results fun _ _ _ t => m.status t = 0 :=
    fun _ _ _ _ entry run => (allResults entry run).2.2.2
  have refStatus : m.Results fun l s _ t => m.status t = (reference (m.key l s).bytes
      (readConnection (m.read s) (m.key l s).conn)).1 := status
  have capacity : m.Results fun _ _ _ t => m.status t ≠ 1 := by
    intro l s trace t entry run
    exact fun contradiction => (by decide : (0 : Word) ≠ 1) ((status l s trace t entry run).symm.trans contradiction)
  have output : m.Results fun l s _ t => m.initialMemory t = m.expectedMemory l s :=
    fun _ _ _ _ entry run => (allResults entry run).2.1
  have rollback : m.Results fun _ s _ t => m.status t ≠ 0 → m.initialMemory t = m.initialMemory s :=
    fun l s ev t entry run fail => (fail (status l s ev t entry run)).elim
  have commits : m.Results fun l s _ t => m.status t = 0 ∧ m.initialMemory t = m.expectedMemory l s :=
    fun l s ev t entry run => ⟨status l s ev t entry run, output l s ev t entry run⟩
  have safe : (m.Results fun l s ev _ => ∀ e ∈ ev, Safe .linuxRV (m.key l s) e) ∧
      (∀ l s, m.entry l s → Geometry .linuxRV (m.key l s) ∧ ∃ outside, Borrowed .linuxRV (m.key l s) outside) := by
    constructor
    · intro l s ev t entry run
      rw [(allResults entry run).1]
      exact publicSafe entry.geometry
    · intro l s entry
      exact ⟨entry.geometry, entry.loan⟩
  have abi : m.Results fun l s _ t => m.returned l s t :=
    fun _ _ _ _ entry run => (allResults entry run).2.2.1
  have loading : Quic.Put24.Contract.LoadPreserved .linuxRV := by
    intro l
    rw [l.callIdentity, l.entryIdentity, BitVec.add_assoc, BitVec.add_comm l.slide _, ← BitVec.add_assoc, l.linkedTarget]
  have bound : (∀ l s, m.entry l s → ∃ tr t, m.run l s tr t) ∧
      m.Results (fun l s tr _ => tr.length ≤ 40 + 12 * (m.key l s).bytes.length / 4) := by
    constructor
    · intro l s entry
      obtain ⟨t,run,_⟩ := functional entry
      exact ⟨_,t,run⟩
    · intro l s trace t entry run
      rw [(allResults entry run).1]
      exact publicLength _
  have same : m.Pairs Eq := by
    intro l s ev t l' s' ev' t' entry entry' run run' obs
    exact (allResults entry run).1.trans ((congrArg publicTrace obs).trans (allResults entry' run').1.symm)
  have timing (cost : Observation → Nat) : m.Pairs fun x y => (x.map cost).sum = (y.map cost).sum :=
    fun l s tr t l' s' tr' t' entry entry' run run' obs =>
      congrArg (fun xs => (xs.map cost).sum) (same l s tr t l' s' tr' t' entry entry' run run' obs)
  have interaction : m.Results fun _ _ ev _ => m.normalEvents ev := by
    intro l s ev t entry run e presence
    exact (safe.1 l s ev t entry run e presence).1
  exact ⟨refStatus, capacity, output, output, rollback, commits, safe, ⟨safe, interaction⟩,
    ⟨bound, interaction⟩, interaction, interaction, interaction, interaction, interaction,
    ⟨loading, abi⟩, ⟨safe, interaction⟩, interaction, bound, ⟨bound, interaction⟩,
    commits, same, same, timing, commits, timing, interaction, ⟨rollback, interaction⟩,
    interaction, interaction⟩

end Quic.OnVN.RISCV64
