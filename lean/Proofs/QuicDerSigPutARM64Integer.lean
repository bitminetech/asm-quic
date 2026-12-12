import Proofs.QuicDerSigPutARM64Call

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Quic.DerSigPut.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.DerIntPut (Access address address_nat region contains_address)

private def WriteWithin (allowed : Address → Prop) (s : State)
    (i : Fin Quic.DerIntPut.ARM64.words.length) : Prop :=
  ∀ a w, (Quic.DerIntPut.ARM64.observe
    (Quic.DerIntPut.ARM64.instructions[i.val]'(by exact i.isLt)) s).write = some (a,w) →
    ∀ j < w, allowed (address a j)

private theorem setPCMemFrame {allowed : Address → Prop} (s : State) (pc : Address) :
    MemFrame allowed s.mem (s.setPC pc).mem := MemFrame.refl s.mem

set_option linter.unusedSimpArgs false

private theorem integerMemory7 (base : Address) (s : State) {allowed : Address → Prop}
    :
    MemFrame allowed s.mem (Quic.DerIntPut.ARM64.one base ⟨7, by decide⟩ s).mem := by
  all_goals simp only [Quic.DerIntPut.ARM64.one, Quic.DerIntPut.ARM64.instructions,
    List.getElem_cons_succ, List.getElem_cons_zero, Program.evalInst, execInstWithSvc,
    execMoveWide, execLdr, execAddSubImm, execLogicalShift, execStr, Memory.writeSized,
    AddrMode.baseReg, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, State.advancePC,
    State.setMem, State.writeReg64, State.writeReg]
  exact setPCMemFrame s (s.pc + BitVec.ofInt 64 (-24))

private theorem integerMemory27 (base : Address) (s : State) {allowed : Address → Prop}
    :
    MemFrame allowed s.mem (Quic.DerIntPut.ARM64.one base ⟨27, by decide⟩ s).mem := by
  all_goals simp only [Quic.DerIntPut.ARM64.one, Quic.DerIntPut.ARM64.instructions,
    List.getElem_cons_succ, List.getElem_cons_zero, Program.evalInst, execInstWithSvc,
    execMoveWide, execLdr, execAddSubImm, execLogicalShift, execStr, Memory.writeSized,
    AddrMode.baseReg, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, State.advancePC,
    State.setMem, State.writeReg64, State.writeReg]
  split <;> split
  all_goals first
    | exact setPCMemFrame s (s.pc + BitVec.ofInt 64 (-20))
    | exact MemFrame.refl s.mem

private theorem integerStepMemory (base : Address) (s : State)
    (n : Fin Quic.DerIntPut.ARM64.words.length) {allowed : Address → Prop}
    (inside : WriteWithin allowed s n) :
    MemFrame allowed s.mem (Quic.DerIntPut.ARM64.one base n s).mem := by
  obtain ⟨n, bound⟩ := n
  change n < 30 at bound
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
      n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨
      n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨
      n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  rotate_left 27
  · exact integerMemory27 base s
  rotate_left 9
  · exact integerMemory7 base s
  all_goals simp only [Quic.DerIntPut.ARM64.one, Quic.DerIntPut.ARM64.instructions,
    List.getElem_cons_succ, List.getElem_cons_zero, Program.evalInst, execInstWithSvc,
    execMoveWide, execLdr, execAddSubImm, execLogicalShift, execStr, Memory.writeSized,
    AddrMode.baseReg, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, State.advancePC,
    State.setMem, State.writeReg64, State.writeReg]
  all_goals try exact MemFrame.refl s.mem
  all_goals try
    split <;> try exact MemFrame.refl s.mem
  all_goals try
    split <;> try exact MemFrame.refl s.mem
  all_goals
    first
    | apply MemFrame.byte
      simpa only [Quic.DerIntPut.address_zero] using inside _ 1 rfl 0 (by decide)
    | apply MemFrame.word
      exact inside _ 8 rfl


theorem liftInteger {base integer : Address} {s t : State} {trace : List Access}
    {allowed : Address → Prop}
    (loaded : Quic.DerIntPut.ARM64.HasImage integer s.mem)
    (outside : ∀ j < 120, ¬ allowed (address integer j))
    (run : Quic.DerIntPut.ARM64.Executes integer trace s t)
    (known : ∀ e ∈ trace, e.pc ∈ Quic.DerIntPut.ARM64.ordinary integer)
    (allowedWrites : ∀ e ∈ trace, ∀ a w, e.write = some (a,w) → ∀ j < w, allowed (address a j)) :
    Executes base integer trace s t ∧ MemFrame allowed s.mem t.mem := by
  induction run with
  | stop => exact ⟨.stop _, MemFrame.refl _⟩
  | @next events s t i live fetched tail ih =>
    obtain ⟨n, hn, eq⟩ := List.mem_map.mp (known _ List.mem_cons_self)
    have bound := List.mem_range.mp hn
    let j : Fin Quic.DerIntPut.ARM64.words.length := ⟨n, bound⟩
    have pc : s.pc = Quic.DerIntPut.ARM64.site integer n := by
      rw [eq]
      cases i <;> rfl
    have instruction := Quic.DerIntPut.ARM64.fetchImage integer s.mem loaded j
    rw [pc] at fetched
    have decoded := Option.some.inj (fetched.symm.trans instruction)
    subst i
    rw [← pc] at fetched
    have frame := integerStepMemory integer s j (allowedWrites _ List.mem_cons_self)
    have frameImage := frame.integer loaded outside
    obtain ⟨rest, writes⟩ := ih frameImage
      (fun e he => known e (List.mem_cons_of_mem _ he))
      (fun e he => allowedWrites e (List.mem_cons_of_mem _ he))
    have same := integerObservation fetched ⟨j, by rw [pc]; exact (loaded j).2.2⟩
    have fetchWrapper : fetch base integer s = some (false, Quic.DerIntPut.ARM64.instructions[j.val]'(by exact j.isLt)) := by
      unfold fetch
      rw [fetchSame, fetched]
      rfl
    exact ⟨same ▸ Executes.next live fetchWrapper (by simpa only [evalSame] using rest),
      frame.trans writes⟩

private theorem insideByte {b a : Address} {len width : Nat}
    (valid : (region b len).Valid) (inside : Quic.DerIntPut.Inside (region b len) a width)
    {j : Nat} (hj : j < width) : (region b len).Contains (address a j) := by
  change b.toNat + len ≤ 2^64 at valid
  change b.toNat ≤ a.toNat ∧ a.toNat + width ≤ b.toNat + len at inside
  have small : a.toNat + j < 2^64 := by omega
  have least : (region a width).Valid := by change a.toNat + width ≤ 2^64; omega
  unfold Region.Contains
  rw [address_nat least hj]
  change b.toNat ≤ a.toNat + j ∧ a.toNat + j < b.toNat + len
  omega

theorem invokeInteger {os : OS} {l : Quic.Put24.Contract.Load os.profile} {s : State}
    (loaded : Quic.DerIntPut.ARM64.Loaded os l s) (base : Address) :
    let q := Quic.DerIntPut.ARM64.key (os := os) l s
    ∃ t,
      (Quic.DerIntPut.ARM64.registered os).run l s (Quic.DerIntPut.traceArm q) t ∧
      Executes base l.actualEntry (Quic.DerIntPut.traceArm q) s t ∧
      t.status = .Running ∧ Quic.DerIntPut.ARM64.Frame s t ∧
      MemFrame (fun a => (region q.dst 35).Contains a ∨ (region q.written 8).Contains a) s.mem t.mem := by
  dsimp only
  let q := Quic.DerIntPut.ARM64.key (os := os) l s
  obtain ⟨t, run, live, _, frame, _⟩ := Quic.DerIntPut.ARM64.witness loaded
  have codeValid : (region q.entry 120).Valid := by cases os <;> exact loaded.geometry.codeValid
  have dstApart : (region q.dst 35).Disjoint (region q.entry 120) := by
    cases os <;> exact loaded.geometry.destinationImage
  have countApart : (region q.written 8).Disjoint (region q.entry 120) := by
    cases os <;> exact loaded.geometry.writtenImage
  have writes (e : Access) (member : e ∈ Quic.DerIntPut.traceArm q) (a : Address)
      (width : Nat) (eq : e.write = some (a,width)) (j : Nat) (hj : j < width) :
      (region q.dst 35).Contains (address a j) ∨ (region q.written 8).Contains (address a j) := by
    have safe := Quic.DerIntPut.ARM64.traceSafe os q loaded.geometry
      (Quic.DerIntPut.ARM64.skip_bound l s) e member
    have writable := safe.2.2.1
    rw [eq] at writable
    exact writable.elim (fun h => .inl (insideByte loaded.geometry.destinationValid h hj))
      (fun h => .inr (insideByte loaded.geometry.writtenValid h hj))
  have separate (j : Nat) (bound : j < 120) :
      ¬ ((region q.dst 35).Contains (address l.actualEntry j) ∨
          (region q.written 8).Contains (address l.actualEntry j)) := by
    have atCode := contains_address codeValid bound
    intro hw
    exact hw.elim (fun h => dstApart _ h atCode) (fun h => countApart _ h atCode)
  have ⟨exec, mem⟩ := liftInteger (base := base)
    (allowed := fun a => (region q.dst 35).Contains a ∨ (region q.written 8).Contains a)
    loaded.image separate run.1
    (fun e he => (Quic.DerIntPut.ARM64.traceSafe os q loaded.geometry
      (Quic.DerIntPut.ARM64.skip_bound l s) e he).2.2.2) writes
  exact ⟨t, run, exec, live, frame, mem⟩

end Quic.DerSigPut.ARM64
