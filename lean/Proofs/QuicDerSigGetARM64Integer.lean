import Proofs.QuicDerSigGetARM64Execution
import Proofs.QuicDerIntGetARM64

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace Quic.DerSigGet.ARM64
open Arm64
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address)
open Quic.DerIntGet.ARM64 (ByteFrame)

private def isPair : Instr → Bool
  | .stp .. | .ldp .. => true
  | _ => false

private theorem noPairs : Quic.DerIntGet.ARM64.instructions.all (fun i => !isPair i) = true := by
  decide +kernel

private theorem integerObservation (s : State) (j : Fin Quic.DerIntGet.ARM64.words.length) :
    let i := Quic.DerIntGet.ARM64.instructions[j.val]'(by exact j.isLt)
    observe i s = Quic.DerIntGet.ARM64.observe i s := by
  dsimp only
  have h := List.all_eq_true.mp noPairs _ (List.getElem_mem (l := Quic.DerIntGet.ARM64.instructions) j.isLt)
  generalize Quic.DerIntGet.ARM64.instructions[j.val] = i at *
  cases i <;> simp_all [observe, isPair]

private def WriteWithin (allowed : Address → Prop) (s : State)
    (i : Fin Quic.DerIntGet.ARM64.words.length) : Prop :=
  ∀ a w, (Quic.DerIntGet.ARM64.observe
    (Quic.DerIntGet.ARM64.instructions[i.val]'(by exact i.isLt)) s).write = some (a,w) →
    ∀ j < w, allowed (address a j)

set_option linter.unusedSimpArgs false

private theorem integerStepMemory (base : Address) (s : State)
    (n : Fin Quic.DerIntGet.ARM64.words.length) {allowed : Address → Prop}
    (inside : WriteWithin allowed s n) :
    ByteFrame allowed s.mem (Quic.DerIntGet.ARM64.one base n s).mem := by
  obtain ⟨n, bound⟩ := n
  change n < 64 at bound
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
      n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨
      n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨
      n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨
      n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 ∨
      n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 47 ∨
      n = 48 ∨ n = 49 ∨ n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 ∨
      n = 56 ∨ n = 57 ∨ n = 58 ∨ n = 59 ∨ n = 60 ∨ n = 61 ∨ n = 62 ∨ n = 63 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Quic.DerIntGet.ARM64.one, Quic.DerIntGet.ARM64.instructions,
    List.getElem_cons_succ, List.getElem_cons_zero, Program.evalInst, execInstWithSvc,
    execMoveWide, execLdr, execAddSubImm, execAddSubShift, execLogicalImm, execLogicalShift, execStr, Memory.writeSized,
    AddrMode.baseReg, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, State.advancePC,
    State.setMem, State.setPC, State.setPState, State.writeReg64, State.writeReg]
  all_goals try exact ByteFrame.refl s.mem
  all_goals try
    split <;> try exact ByteFrame.refl s.mem
  all_goals try
    split <;> try exact ByteFrame.refl s.mem
  all_goals try split <;> try exact ByteFrame.refl s.mem
  all_goals
    first
    | apply ByteFrame.byte
      simpa only [Quic.DerIntGet.address_zero] using inside _ 1 rfl 0 (by decide)
    | apply ByteFrame.word
      exact inside _ 8 rfl


theorem liftInteger {base integer : Address} {s t : State} {trace : List Access}
    {allowed : Address → Prop}
    (loaded : Quic.DerIntGet.ARM64.HasImage integer s.mem)
    (outside : ∀ j < 256, ¬ allowed (address integer j))
    (run : Quic.DerIntGet.ARM64.Executes integer trace s t)
    (known : ∀ e ∈ trace, ∃ n, n < 64 ∧ e.pc = Quic.DerIntGet.ARM64.site integer n)
    (allowedWrites : ∀ e ∈ trace, ∀ a w, e.write = some (a,w) → ∀ j < w, allowed (address a j)) :
    Executes base integer trace s t ∧ ByteFrame allowed s.mem t.mem := by
  induction run with
  | stop => exact ⟨.stop _, ByteFrame.refl _⟩
  | @next events s t i live fetched tail ih =>
    obtain ⟨n, bound, eq⟩ := known _ List.mem_cons_self
    let j : Fin Quic.DerIntGet.ARM64.words.length := ⟨n, bound⟩
    have pc : s.pc = Quic.DerIntGet.ARM64.site integer n := by
      have h : (Quic.DerIntGet.ARM64.observe i s).pc = s.pc := by cases i <;> rfl
      exact h.symm.trans eq
    have instruction := Quic.DerIntGet.ARM64.fetchImage integer s.mem loaded j
    rw [pc] at fetched
    have decoded := Option.some.inj (fetched.symm.trans instruction)
    subst i
    rw [← pc] at fetched
    have frame := integerStepMemory integer s j (allowedWrites _ List.mem_cons_self)
    have frameImage := Quic.DerIntGet.ARM64.image_of_agrees _ _ _ loaded frame.1
      (fun j bound => frame.2 _ (outside j bound))
    obtain ⟨rest, writes⟩ := ih frameImage
      (fun e he => known e (List.mem_cons_of_mem _ he))
      (fun e he => allowedWrites e (List.mem_cons_of_mem _ he))
    have same := integerObservation s j
    have fetchWrapper : fetch base integer s = some (false, Quic.DerIntGet.ARM64.instructions[j.val]'(by exact j.isLt)) := by
      unfold fetch
      rw [fetchSame, fetched]
      rfl
    exact ⟨same ▸ Executes.next live fetchWrapper (by simpa only [evalSame] using rest),
      frame.trans writes⟩

open Quic.Baseline (Region)
open Quic.DerIntGet (Inside region)
open Quic.Put24.Contract (Load)

private theorem insideByte {b a : Address} {len width : Nat}
    (valid : (region b len).Valid) (inside : Inside (region b len) a width)
    {j : Nat} (hj : j < width) : (region b len).Contains (address a j) := by
  change b.toNat + len ≤ 2^64 at valid
  change b.toNat ≤ a.toNat ∧ a.toNat + width ≤ b.toNat + len at inside
  have small : a.toNat + j < 2^64 := by omega
  have cap : (region a width).Valid := by change a.toNat + width ≤ 2^64; omega
  unfold Region.Contains
  rw [Quic.DerIntGet.add_toNat a cap hj]
  change b.toNat ≤ a.toNat + j ∧ a.toNat + j < b.toNat + len
  omega

def IntegerOutput (q : Quic.DerIntGet.Public) (t : State) : Prop :=
  match (Quic.DerIntGet.result q).2 with
  | none => True
  | some v => t.mem.read64 q.next = BitVec.ofNat 64 v.next ∧
      match v.magnitude with
      | none => True
      | some bytes => Quic.DerIntGet.slice t.mem.read8 q.magnitude 32 = bytes ∧
          Quic.DerIntGet.CanonicalPrefix ((q.bytes.take q.count).drop q.start) bytes (v.next - q.start)

theorem invokeInteger {os : OS} {l inner : Load os.profile} {s : State}
    {inputExtent site : Nat} (linked : Nested l inner site)
    (loaded : Quic.DerIntGet.ARM64.Loaded os inner ⟨s, ⟨inputExtent, 8, 32⟩⟩) :
    let q := Quic.DerIntGet.ARM64.key (os := os) inner s
    let trace := Quic.DerIntGet.ARM64.traceArm q
    ∃ t, IntegerRun (os := os) l inputExtent site trace s t ∧
      StableExecutes l.actualEntry (integerActual l) trace s t ∧
      t.status = .Running ∧ Quic.DerIntGet.ARM64.Frame s t ∧
      (t.readReg64 .x0).toNat = (Quic.DerIntGet.plannedResult q).1 ∧
      t.mem = Quic.DerIntGet.ARM64.finalMem q s.mem ∧
      ByteFrame (fun a => (region q.next 8).Contains a ∨ (region q.magnitude 32).Contains a) s.mem t.mem ∧
      IntegerOutput q t := by
  dsimp only
  let q := Quic.DerIntGet.ARM64.key (os := os) inner s
  obtain ⟨t, hw⟩ := Quic.DerIntGet.ARM64.witness loaded
  have geom : Quic.DerIntGet.Geometry os.profile 256 q ⟨inputExtent, 8, 32⟩ := loaded.geometry
  have allowed (e : Access) (he : e ∈ Quic.DerIntGet.ARM64.traceArm q) (a : Address)
      (w : Nat) (write : e.write = some (a,w)) (j : Nat) (hj : j < w) :
      (region q.next 8).Contains (address a j) ∨ (region q.magnitude 32).Contains (address a j) := by
    have safe := (Quic.DerIntGet.ARM64.traceSafe geom e he).2.2
    rw [write] at safe
    change Inside q.nextRegion a w ∨ Inside q.magnitudeRegion a w at safe
    have next (h : Inside q.nextRegion a w) : Inside (region q.next 8) a w := by
      change q.next.toNat ≤ a.toNat ∧ a.toNat + w ≤ q.next.toNat + q.nextCapacity at h
      change q.next.toNat ≤ a.toNat ∧ a.toNat + w ≤ q.next.toNat + 8
      have cap : q.nextCapacity ≤ 8 := geom.declaredNext
      omega
    have mag (h : Inside q.magnitudeRegion a w) : Inside (region q.magnitude 32) a w := by
      change q.magnitude.toNat ≤ a.toNat ∧ a.toNat + w ≤ q.magnitude.toNat + q.magnitudeCapacity at h
      change q.magnitude.toNat ≤ a.toNat ∧ a.toNat + w ≤ q.magnitude.toNat + 32
      have cap : q.magnitudeCapacity ≤ 32 := geom.declaredMagnitude
      omega
    exact safe.elim (fun h => .inl (insideByte geom.nextValid (next h) hj))
      (fun h => .inr (insideByte geom.magnitudeValid (mag h) hj))
  have separate (j : Nat) (bound : j < 256) :
      ¬ ((region q.next 8).Contains (address inner.actualEntry j) ∨
          (region q.magnitude 32).Contains (address inner.actualEntry j)) := by
    have atCode := Quic.DerIntGet.contains_of_index q.entry geom.codeValid bound
    exact fun h => h.elim
      (fun h => geom.disjoint _ (by simp) _ (by simp) _ h atCode)
      (fun h => geom.disjoint _ (by simp) _ (by simp) _ h atCode)
  obtain ⟨exec, frame⟩ := liftInteger (base := l.actualEntry)
    (allowed := fun a => (region q.next 8).Contains a ∨ (region q.magnitude 32).Contains a) loaded.imageLoaded separate hw.run.1
    (fun e he => (Quic.DerIntGet.ARM64.traceSafe geom e he).1) allowed
  have dest : inner.actualEntry = integerActual l := linked.2.2.2.1
  rw [dest] at exec
  have run := hw.run
  have ext : t.extents = ⟨inputExtent, 8, 32⟩ := run.2.2.2
  have raw : (Quic.DerIntGet.ARM64.registered os).run inner ⟨s, ⟨inputExtent,8,32⟩⟩
      (Quic.DerIntGet.ARM64.traceArm q) ⟨t.state, ⟨inputExtent,8,32⟩⟩ := by
    cases t with
    | mk state extents =>
      change extents = ⟨inputExtent, 8, 32⟩ at ext
      subst extents
      exact run
  have stable : Stable s t.state := by
    refine ⟨?_, ?_⟩
    · simpa only [ambient] using (congrArg ambient hw.frame.2)
    · intro i bound _ _
      apply hw.frame.1
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      intro bad
      rcases bad with e | e | e | e | e | e <;> subst i <;> contradiction
  exact ⟨t.state, ⟨inner, linked, loaded, raw⟩, ⟨exec, stable⟩, hw.live, hw.frame,
    hw.status, hw.mem, frame, (Quic.DerIntGet.ARM64.output os _ _ _ _ loaded hw.run).1⟩

end Quic.DerSigGet.ARM64
