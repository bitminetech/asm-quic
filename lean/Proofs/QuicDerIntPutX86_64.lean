import Proofs.QuicDerIntPutX86_64Output
import Proofs.QuicDerIntPutX86_64Trace

set_option maxHeartbeats 4000000

namespace Quic.DerIntPut.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Load)

theorem Executes.unique {base a b s t u target}
    (ha : Executes base a s t) (hb : Executes base b s u)
    (ta : t.rip = target) (tb : u.rip = target)
    (na : ∀ e ∈ a, e.pc ≠ target) (nb : ∀ e ∈ b, e.pc ≠ target) :
    a = b ∧ t = u := by
  have tracePC (inst : Instr) (state : Cpu) : (observe inst state).pc = state.rip := by
    unfold observe
    split <;> rfl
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


theorem stopAtReturn {os : OS} {l : Load os.profile} {g : Guest} {t : Cpu} (h : Loaded os l g)
    (copy : CopyState (key (os := os) l g.cpu) g.cpu t (32 - (key (os := os) l g.cpu).skip))
    (mem : t.mem = copyMem (key (os := os) l g.cpu) g.cpu.mem (32 - (key (os := os) l g.cpu).skip)) :
    ∃ u, Executes l.actualEntry [event l.actualEntry 92, readAt l.actualEntry 94 g.cpu.regs.rsp 8] t u ∧
      u.rip = callReturn l ∧ u.ms = none ∧ u.regs.rax = 0 ∧
      u.regs.rsp = g.cpu.regs.rsp + 8 ∧ Frame g.cpu u ∧ u.mem = t.mem := by
  let p := key (os := os) l g.cpu
  let b := l.actualEntry
  let is : List Index := [⟨28, by decide⟩, ⟨29, by decide⟩]
  have bound : p.prefixSize + (32-p.skip) ≤ 35 := by have := prefixSize_bound p; omega
  have frame : ByteFrame (Outputs p) g.cpu.mem t.mem := by
    rw [mem]
    exact copyOutputs p h.geometry _ _ bound
  have img : HasImage b t.mem := frame.image h
  have ret := frame.stack h
  have pc : t.rip = address b 92 := by simpa using copy.pc
  have ready : BlockReady b is t := by
    simp [is, BlockReady, offset, offsets, scalar, pc, copy.live, img, ret, h.canonical, copy.stack,
      atPC, write, Regs.set, logical, Cpu.undefBit]
  have obs : blockTrace b is t = [event b 92, readAt b 94 g.cpu.regs.rsp 8] := by
    simp [is, blockTrace, scalar, observe, inst, encodings, pc, copy.stack, atPC, write, Regs.set,
      logical, Cpu.undefBit, event, readAt]
  refine ⟨blockEnd b is t, obs ▸ blockVerified (codeCanonical h) ready, ?_, copy.live, rfl, ?_,
    copy.frame.trans (blockFrame (is := is)), rfl⟩
  · simpa [is, blockEnd, scalar, atPC, write, Regs.set, logical, Cpu.undefBit, returned, copy.stack] using ret
  · simp [is, blockEnd, scalar, atPC, write, Regs.set, logical, Cpu.undefBit, returned, copy.stack]

theorem trace_profile (os : OS) (p : Public) : trace os.profile p = traceX86 p := by
  cases os <;> rfl

theorem skip_bound {os : OS} (l : Load os.profile) (s : Cpu) :
    (key (os := os) l s).skip < 32 :=
  (reference_split (length_slice s.mem.read s.regs.rdi 32)).1

theorem witness {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s) :
    ∃ t, (registered os).run l s (traceX86 (key (os := os) l s.cpu)) t ∧
      t.cpu.ms = none ∧ t.cpu.regs.rax = 0 ∧ t.cpu.regs.rsp = s.cpu.regs.rsp + 8 ∧ Frame s.cpu t.cpu ∧
      t.cpu.mem = copyMem (key (os := os) l s.cpu) s.cpu.mem (32 - (key (os := os) l s.cpu).skip) := by
  let p := key (os := os) l s.cpu
  obtain ⟨startup, init, start⟩ := scanStart h
  obtain ⟨scanned, scan, atStop⟩ := scanPrefix h start (Nat.le_refl p.skip)
  obtain ⟨stopped, exit, atHeader⟩ := scanExit h atStop
  obtain ⟨header, outputs, atCopy, hmem⟩ := headerRoutine h atHeader
  obtain ⟨copied, copies, atReturn, cmem⟩ := copyLoop h atCopy hmem (32-p.skip) (Nat.le_refl _)
  obtain ⟨t, cameBack, pc, live, stat, stack, frame, mem⟩ := stopAtReturn h atReturn cmem
  refine ⟨{ s with cpu := t }, ?_, live, stat, stack, frame, mem.trans cmem⟩
  refine ⟨?_, pc, ?_, rfl⟩
  · rw [traceParts]
    exact executesJoin (executesJoin (executesJoin (executesJoin (executesJoin init scan) exit) outputs) copies) cameBack
  · intro e he eq
    have safe := traceSafe os p h.geometry (skip_bound l s.cpu) e he
    exact h.returnOutside (eq ▸ safe.1)

theorem allRuns {os : OS} {l : Load os.profile} {s t : Guest} {es : List Access}
    (h : Loaded os l s) (run : (registered os).run l s es t) :
    es = traceX86 (key (os := os) l s.cpu) ∧ t.cpu.ms = none ∧ t.cpu.regs.rax = 0 ∧
      t.cpu.regs.rsp = s.cpu.regs.rsp + 8 ∧ Frame s.cpu t.cpu ∧
      t.cpu.mem = copyMem (key (os := os) l s.cpu) s.cpu.mem (32 - (key (os := os) l s.cpu).skip) := by
  obtain ⟨w, ⟨exec, ret, stops, _⟩, live, stat, stack, frame, mem⟩ := witness h
  obtain ⟨ev, states⟩ := Executes.unique run.1 exec run.2.1 ret run.2.2.1 stops
  exact ⟨ev, states ▸ live, states ▸ stat, states ▸ stack, states ▸ frame, states ▸ mem⟩

theorem output (os : OS) : Output (registered os) := by
  intro l s t es h run
  let p := key (os := os) l s.cpu
  let n := 32-p.skip
  let input := slice s.cpu.mem.read s.cpu.regs.rdi 32
  have spec := reference_split (length_slice s.cpu.mem.read s.cpu.regs.rdi 32)
  obtain ⟨_, _, _, _, _, mem⟩ := allRuns h run
  have bound : p.prefixSize + n ≤ 35 := by
    have hp := prefixSize_bound p
    dsimp [n]
    omega
  have encodedPrefix : p.prefixSize = 2 + (if p.pad then 1 else 0) := by
    unfold Public.prefixSize
    split <;> decide
  have spec' : reference input = [2, UInt8.ofNat (contentSize p)] ++
      (if p.pad then [0] else []) ++ slice s.cpu.mem.read (address p.src p.skip) n := by
    have eq := spec.2.2
    change reference input = _ at eq
    have sliceEq := slice_take_drop s.cpu.mem.read s.cpu.regs.rdi 32 p.skip
      (Nat.le_of_lt (skip_bound l s.cpu))
    change input.drop p.skip = slice s.cpu.mem.read (address p.src p.skip) n at sliceEq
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
  change (reference input).length ≤ 35 ∧ t.cpu.mem.readSize .q p.written =
    BitVec.ofNat 64 (reference input).length ∧
    slice t.cpu.mem.read p.dst (reference input).length = reference input ∧
    (∀ a, ¬(region p.dst (reference input).length).Contains a →
       ¬(region p.written 8).Contains a → t.cpu.mem.read a = s.cpu.mem.read a) ∧
    (t.readable = s.readable ∧ t.writable = s.writable ∧ t.executable = s.executable)
  rw [length, mem]
  refine ⟨bound, ?_, ?_, ?_, ?_⟩
  · rw [copyLength p h.geometry _ _ bound, length']
  · rw [copyBytes p h.geometry _ _ bound, spec']
  · intro a hd hw
    exact copyFrame p h.geometry _ _ bound a (fun notFrame => notFrame.elim hd hw)
  · rw [run.2.2.2]
    exact ⟨rfl, rfl, rfl⟩

theorem baseline (os : OS) : Quic.Baseline.Equal (requirements (registered os)) := by
  apply completed (registered os)
  · intro l s t es h run
    exact (allRuns h run).2.2.1
  · exact output os
  · intro l s es t h run e he
    rw [(allRuns h run).1] at he
    have safe := traceSafe os (key (os := os) l s.cpu) h.geometry (skip_bound l s.cpu) e he
    have length : imageExtent os.profile = 95 := by cases os <;> rfl
    rw [length]
    exact ⟨safe.1, safe.2.1, safe.2.2.1⟩
  · intro l s t es h run
    obtain ⟨_, live, _, stack, frame, _⟩ := allRuns h run
    exact ⟨run.2.1, live, stack, frame⟩
  · constructor
    · intro l s h
      obtain ⟨t, run, _⟩ := witness h
      exact ⟨_, t, run⟩
    · intro l s es t h run
      rw [(allRuns h run).1]
      have b : retirementBound os.profile = 273 := by cases os <;> rfl
      rw [b]
      exact traceBound _ (skip_bound l s.cpu)
  · intro l s es t h run
    rw [trace_profile]
    exact (allRuns h run).1
  · intro l s es t h run
    rw [(allRuns h run).1]
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    have hmem := (traceSafe os _ h.geometry (skip_bound l s.cpu) e he).2.2.2
    change (if e.pc ∈ ordinary l.actualEntry then none else _) = none
    exact if_pos hmem

end Quic.DerIntPut.X86_64

namespace X86_64.quic_der_int_put
open Quic.DerIntPut.X86_64

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end X86_64.quic_der_int_put
