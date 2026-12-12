import Proofs.QuicDerIntPutARM64Output
import Proofs.QuicDerIntPutARM64Trace

set_option maxHeartbeats 4000000

namespace Quic.DerIntPut.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Load)

theorem Executes.unique {base a b s t u target}
    (ha : Executes base a s t) (hb : Executes base b s u)
    (ta : t.pc = target) (tb : u.pc = target)
    (na : ∀ e ∈ a, e.pc ≠ target) (nb : ∀ e ∈ b, e.pc ≠ target) :
    a = b ∧ t = u := by
  have tracePC (inst : Instr) (state : State) : (observe inst state).pc = state.pc := by
    cases inst <;> rfl
  induction ha generalizing b u with
  | stop s =>
    cases hb with
    | stop => exact ⟨rfl, rfl⟩
    | @next es _ _ inst _ _ _ =>
      exact False.elim (nb _ (by simp) ((tracePC inst s).trans ta))
  | @next es s t inst live fetch tail ih =>
    cases hb with
    | stop =>
      exact False.elim (na _ (by simp) ((tracePC inst s).trans tb))
    | @next es' _ _ inst' live' fetch' tail' =>
      obtain rfl := Option.some.inj (fetch.symm.trans fetch')
      obtain ⟨rfl, rfl⟩ := ih tail' ta tb (fun e he => na e (by simp [he]))
        (fun e he => nb e (by simp [he]))
      exact ⟨rfl, rfl⟩

theorem stopAtReturn {os : OS} {l : Load os.profile} {s t : State} (h : Loaded os l s)
    (copy : CopyState (key (os := os) l s) s t (32 - (key (os := os) l s).skip))
    (mem : t.mem = copyMem (key (os := os) l s) s.mem (32 - (key (os := os) l s).skip)) :
    ∃ u, Executes l.actualEntry (sites l.actualEntry [112, 116]) t u ∧
      u.pc = callReturn l ∧ u.status = .Running ∧ src u = 0 ∧ Frame s u ∧ u.mem = t.mem := by
  let p := key (os := os) l s
  let b := l.actualEntry
  have ha := prefixSize_bound p
  have bound : p.prefixSize + (32-p.skip) ≤ 35 := by omega
  have frame : ByteFrame (Outputs p) s.mem t.mem := by
    rw [mem]
    exact copyOutputs p h.geometry _ _ bound
  have img : HasImage b t.mem := ByteFrame.image h frame
  have pc : t.pc = site b 28 := by simpa using copy.pc
  have live := copy.live
  have lr : r64 t .lr = callReturn l := copy.link.trans h.link
  let is := [28, 29]
  have ready : BlockReady b is t := by
    simp [is, BlockReady, scalar, allowed, pc, img, live, State.setPC, State.writeReg64]
  refine ⟨blockEnd b is t, blockVerified ready, ?_, ?_, ?_,
    copy.frame.trans (blockFrame ready), ?_⟩
  · have reg : (t.regs.read 30#5) = callReturn l := lr
    simpa [is, blockEnd, scalar, State.setPC, State.writeReg64, r64, State.readReg64,
      RegFile.read, RegFile.write] using reg
  · exact live
  · rfl
  · rfl

theorem trace_profile (os : OS) (p : Public) : trace os.profile p = traceArm p := by
  cases os <;> rfl

theorem skip_bound {os : OS} (l : Load os.profile) (s : State) :
    (key (os := os) l s).skip < 32 :=
  (reference_split (length_slice s.mem.read8 (src s) 32)).1

theorem witness {os : OS} {l : Load os.profile} {s : State} (h : Loaded os l s) :
    ∃ t, (registered os).run l s (traceArm (key (os := os) l s)) t ∧
      t.status = .Running ∧ src t = 0 ∧ Frame s t ∧
      t.mem = copyMem (key (os := os) l s) s.mem (32 - (key (os := os) l s).skip) := by
  let p := key (os := os) l s
  obtain ⟨startup, init, start⟩ := scanStart h
  obtain ⟨scanned, scan, atStop⟩ := scanPrefix h start (Nat.le_refl p.skip)
  obtain ⟨stopped, exit, atHeader⟩ := scanExit h atStop
  obtain ⟨header, outputs, atCopy, hmem⟩ := headerRoutine h atHeader
  obtain ⟨copied, copies, atReturn, cmem⟩ := copyLoop h atCopy hmem (32-p.skip) (Nat.le_refl _)
  obtain ⟨t, returned, pc, live, stat, frame, mem⟩ := stopAtReturn h atReturn cmem
  refine ⟨t, ?_, live, stat, frame, mem.trans cmem⟩
  refine ⟨?_, pc, ?_⟩
  · rw [traceParts]
    exact join (join (join (join (join init scan) exit) outputs) copies) returned
  · intro e he eq
    have safe := traceSafe os p h.geometry (skip_bound l s) e he
    exact h.returnOutside (eq ▸ safe.1)

theorem allRuns {os : OS} {l : Load os.profile} {s t : State} {es : List Access}
    (h : Loaded os l s) (run : (registered os).run l s es t) :
    es = traceArm (key (os := os) l s) ∧ t.status = .Running ∧ src t = 0 ∧ Frame s t ∧
      t.mem = copyMem (key (os := os) l s) s.mem (32 - (key (os := os) l s).skip) := by
  obtain ⟨w, ⟨exec, ret, stops⟩, live, stat, frame, mem⟩ := witness h
  obtain ⟨rfl, rfl⟩ := run.1.unique exec run.2.1 ret run.2.2 stops
  exact ⟨rfl, live, stat, frame, mem⟩

theorem output (os : OS) : Output (registered os) := by
  intro l s t es h run
  let p := key (os := os) l s
  let n := 32-p.skip
  let input := slice s.mem.read8 (src s) 32
  have spec := reference_split (length_slice s.mem.read8 (src s) 32)
  obtain ⟨_, _, _, _, mem⟩ := allRuns h run
  have bound : p.prefixSize + n ≤ 35 := by
    have hp := prefixSize_bound p
    dsimp [n]
    omega
  have encodedPrefix : p.prefixSize = 2 + (if p.pad then 1 else 0) := by
    unfold Public.prefixSize
    split <;> decide
  have spec' : reference input = [2, UInt8.ofNat (contentSize p)] ++
      (if p.pad then [0] else []) ++ slice s.mem.read8 (address p.src p.skip) n := by
    have eq := spec.2.2
    change reference input = _ at eq
    have sliceEq := slice_take_drop s.mem.read8 (src s) 32 p.skip
      (Nat.le_of_lt (skip_bound l s))
    change input.drop p.skip = slice s.mem.read8 (address p.src p.skip) n at sliceEq
    cases sign : p.pad
    · change reference input = [2, UInt8.ofNat (contentSize p)] ++ _ ++ _
      change reference input = [2, UInt8.ofNat (contentSize p)] ++
        List.replicate (if p.pad then 1 else 0) 0 ++ input.drop p.skip at eq
      simpa [sign, sliceEq] using eq
    · change reference input = [2, UInt8.ofNat (contentSize p)] ++
        List.replicate (if p.pad then 1 else 0) 0 ++ input.drop p.skip at eq
      simpa [sign, sliceEq] using eq
  have length : (reference input).length = p.prefixSize + n := by
    rw [spec', encodedPrefix]
    cases p.pad <;> simp [length_slice] <;> omega
  have length' : contentSize p + 2 = p.prefixSize + n := by
    rw [encodedPrefix]
    unfold contentSize
    dsimp [n]
    omega
  change (reference input).length ≤ 35 ∧ t.mem.read64 p.written =
    BitVec.ofNat 64 (reference input).length ∧
    slice t.mem.read8 p.dst (reference input).length = reference input ∧
    (∀ a, ¬(region p.dst (reference input).length).Contains a →
       ¬(region p.written 8).Contains a → t.mem.read8 a = s.mem.read8 a) ∧
    (∀ a, t.mem.perm a = s.mem.perm a)
  rw [length, mem]
  refine ⟨bound, ?_, ?_, ?_, (copyFrame p h.geometry _ _ bound).1⟩
  · rw [copyLength p h.geometry _ _ bound, length']
  · rw [copyBytes p h.geometry _ _ bound, spec']
  · intro a hd hw
    unfold Memory.read8
    rw [(copyFrame p h.geometry _ _ bound).2 a (fun notFrame => notFrame.elim hd hw)]

theorem baseline (os : OS) : Quic.Baseline.Equal (requirements (registered os)) := by
  apply completed (registered os)
  · intro l s t es h run
    exact (allRuns h run).2.2.1
  · exact output os
  · intro l s es t h run e he
    rw [(allRuns h run).1] at he
    have safe := traceSafe os (key (os := os) l s) h.geometry (skip_bound l s) e he
    have length : imageExtent os.profile = 120 := by cases os <;> rfl
    rw [length]
    exact ⟨safe.1, safe.2.1, safe.2.2.1⟩
  · intro l s t es h run
    exact ⟨run.2.1, (allRuns h run).2.1, (allRuns h run).2.2.2.1⟩
  · constructor
    · intro l s h
      obtain ⟨t, run, _⟩ := witness h
      exact ⟨_, t, run⟩
    · intro l s es t h run
      rw [(allRuns h run).1]
      have b : retirementBound os.profile = 272 := by cases os <;> rfl
      rw [b]
      exact traceBound _ (skip_bound l s)
  · intro l s es t h run
    rw [trace_profile]
    exact (allRuns h run).1
  · intro l s es t h run
    rw [(allRuns h run).1]
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    have hmem := (traceSafe os _ h.geometry (skip_bound l s) e he).2.2.2
    change (if e.pc ∈ ordinary l.actualEntry then none else _) = none
    exact if_pos hmem

end Quic.DerIntPut.ARM64

namespace ARM64.quic_der_int_put
open Quic.DerIntPut.ARM64

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end ARM64.quic_der_int_put
