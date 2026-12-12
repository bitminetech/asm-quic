import Proofs.QuicSigalgsOkX86_64Execution
import Proofs.QuicSigalgsOkBaseline
import Std.Tactic.BVDecide

namespace Quic.SigalgsOk.X86_64

open X86
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load)

private theorem uniqueReturn {base ret : Address} {s t u : Cpu} {events other : List Access}
    (one : Executes base events s t)
    (two : Executes base other s u)
    (onePC : t.rip = ret) (twoPC : u.rip = ret)
    (oneEarly : ∀ e ∈ events, e.pc ≠ ret) (twoEarly : ∀ e ∈ other, e.pc ≠ ret) :
    t = u ∧ events = other := by
  induction one generalizing other u with
  | stop =>
    cases two with
    | stop => exact ⟨rfl, rfl⟩
    | next =>
      have never := twoEarly _ (List.mem_cons_self)
      exact False.elim (never ((observePC _ _).trans onePC))
  | next live loaded path ih =>
    cases two with
    | stop =>
      have never := oneEarly _ (List.mem_cons_self)
      exact False.elim (never ((observePC _ _).trans twoPC))
    | next live' loaded' trail =>
      have same := Option.some.inj (loaded.symm.trans loaded')
      cases same
      obtain ⟨out, traceEq⟩ := ih trail onePC twoPC
        (fun e he => oneEarly e (List.mem_cons_of_mem _ he))
        (fun e he => twoEarly e (List.mem_cons_of_mem _ he))
      exact ⟨out, congrArg (List.cons _) traceEq⟩

private theorem roundtrip_writeN_frame (m : Mem) (a b v : BitVec 64) : ∀ n : Nat, (∀ j : Nat, j < n → a + BitVec.ofNat 64 j ≠ b) →
    (m.writeN a v n).read b = m.read b
  | 0, _ => rfl
  | n + 1, h => by
    show ((m.write a (v.setWidth 8)).writeN (a + 1) (v >>> 8) n).read b = m.read b
    rw [roundtrip_writeN_frame _ (a + 1) b (v >>> 8) n (fun j hj e => h (j + 1) (by omega) (by rw [← e]; bv_omega))]
    exact Mem.read_write_ne _ _ _ _ (fun e => h 0 (by omega) (by rw [e]; bv_omega))

/-- Inside its span (`n ≤ 8`), a store of `n` bytes reads back byte `k` of the value at `a + k`. -/
private theorem roundtrip_writeN_in (m : Mem) : ∀ (n : Nat) (a v : BitVec 64) (k : Nat), k < n → n ≤ 8 →
    (m.writeN a v n).read (a + BitVec.ofNat 64 k) = (v >>> (8 * k)).setWidth 8
  | 0, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, a, v, k, hk, hn => by
    show ((m.write a (v.setWidth 8)).writeN (a + 1) (v >>> 8) n).read (a + BitVec.ofNat 64 k) = _
    cases k with
    | zero =>
      rw [roundtrip_writeN_frame _ (a + 1) _ (v >>> 8) n (fun j hj e => by bv_omega),
        show a + BitVec.ofNat 64 0 = a by simp, Mem.read_write_same]
      simp
    | succ k =>
      rw [show a + BitVec.ofNat 64 (k + 1) = a + 1 + BitVec.ofNat 64 k by bv_omega,
        roundtrip_writeN_in _ n (a + 1) (v >>> 8) k (by omega) (by omega), ← BitVec.shiftRight_add]
      congr 2; omega

/-- A read of `n` bytes from a memory whose byte at `a + k` is `v`'s byte `k`: `v`'s low `8n` bits. -/
private theorem roundtrip_readN_bytes (m : Mem) : ∀ (n : Nat) (a v : BitVec 64),
    (∀ k : Nat, k < n → m.read (a + BitVec.ofNat 64 k) = (v >>> (8 * k)).setWidth 8) →
    ∀ i : Nat, (m.readN a n).getLsbD i = (decide (i < 8 * n) && v.getLsbD i)
  | 0, _, _, _, i => by simp [Mem.readN]
  | n + 1, a, v, h, i => by
    have h0 := h 0 (by omega)
    simp only [Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.add_zero] at h0
    have ih := roundtrip_readN_bytes m n (a + 1) (v >>> 8) (fun k hk => by
      rw [show a + 1 + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) by bv_omega, h (k + 1) (by omega),
        ← BitVec.shiftRight_add]
      congr 2; omega)
    show (((m.readN (a + 1) n) <<< 8) ||| (m.read a).setWidth 64).getLsbD i = _
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, h0, BitVec.getLsbD_setWidth]
    by_cases hi : i < 8
    · simp [hi, show i < 64 by omega, show i < 8 * (n + 1) by omega]
    · rw [ih (i - 8), BitVec.getLsbD_ushiftRight, show 8 + (i - 8) = i by omega]
      by_cases h64 : i < 64
      · simp [hi, h64, show (i - 8 < 8 * n) ↔ (i < 8 * (n + 1)) by omega]
      · simp [hi, h64, BitVec.getLsbD_of_ge v i (by omega)]

/-- **THE ROUND TRIP.** A quadword written at `a` reads back at `a`. -/
theorem roundtrip_readSize_writeSize_q (m : Mem) (a v : BitVec 64) : (m.writeSize .q a v).readSize .q a = v := by
  show (m.writeN a v 8).readN a 8 = v
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [roundtrip_readN_bytes _ 8 a v (fun k hk => roundtrip_writeN_in m 8 a v k hk (Nat.le_refl _)) i]
  simp [show i < 8 * 8 by omega]


open Quic.Put24.Contract (Load)

private theorem modelExec (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s) :
    ∃ t, (registered os).run l s (trace (key (os := os) l s)) t ∧
      t.regs.rax = 0 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ Frame s t ∧
      t.mem = s.mem.writeSize .q (key (os := os) l s).output (reference (key (os := os) l s).bytes).2 := by
  let p := key (os := os) l s
  obtain ⟨rows, t, head, indices, events, ret, status, stack, mem⟩ := checkedPlan os l s h
  have safe (e : Access) (he : e ∈ trace p) : Safe os p e :=
    safeTrace os p h.geometry (sliceLength _ _ _) e he
  have safeRows (e : Access) (he : e ∈ rows.map Prod.snd) : Safe os p e :=
    safe e (events ▸ he)
  have outside (e : Access) (he : e ∈ trace p) : e.pc ≠ p.returnPC := by
    intro eq
    have ⟨positive, code, _⟩ := safe e he
    apply h.returnOutside
    have size : imageExtent os.profile = 90 := by cases os <;> rfl
    change p.entry.toNat ≤ e.pc.toNat ∧
      e.pc.toNat + e.fetch ≤ p.entry.toNat + imageExtent os.profile at code
    rw [size, eq] at code
    change p.entry.toNat ≤ (callReturn l).toNat ∧
      (callReturn l).toNat < p.entry.toNat + 90
    change p.entry.toNat ≤ p.returnPC.toNat ∧
      p.returnPC.toNat < p.entry.toNat + 90
    omega
  have run := executePlan os p h.geometry rows indices s t head h.live h.image
    h.codeCanonical rfl h.returnWord h.canonical (fun e he => outside e (events ▸ he)) safeRows
  rw [events] at run
  have frame := planFrame p.entry rows s t indices head
  have live : t.ms = none := (congrArg Cpu.ms frame.2.2.2).trans h.live
  exact ⟨t, ⟨run, ret, outside⟩, status, live, stack, frame, mem⟩

private theorem result (os : OS) (l : Load os.profile) (s t : Cpu) (events : List Access)
    (h : Loaded os l s) (run : (registered os).run l s events t) :
    events = trace (key (os := os) l s) ∧ t.regs.rax = 0 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ Frame s t ∧
      t.mem = s.mem.writeSize .q (key (os := os) l s).output (reference (key (os := os) l s).bytes).2 := by
  obtain ⟨u, exec, stat, live, stack, frame, mem⟩ := modelExec os l s h
  obtain ⟨rfl, rfl⟩ := uniqueReturn run.1 exec.1 run.2.1 exec.2.1 run.2.2 exec.2.2
  exact ⟨rfl, stat, live, stack, frame, mem⟩

private theorem baseline (os : OS) : Quic.Baseline.Equal (requirements (registered os)) := by
  apply completed
  · intro l s events t h run
    exact (result os l s t events h run).2.1
  · intro l s events t h run
    let p := key (os := os) l s
    have mem := (result os l s t events h run).2.2.2.2.2
    change t.mem.readSize .q p.output = (reference p.bytes).2 ∧
      (∀ a, ¬ (region p.output 8).Contains a → t.mem.read a = s.mem.read a) ∧ True
    rw [mem]
    refine ⟨roundtrip_readSize_writeSize_q _ _ _, ?_, trivial⟩
    intro a outside
    apply memoryOther
    intro i hi eq
    exact outside (eq ▸ addressInside _ _ _ h.geometry.outputValid hi)
  · intro l s events t h run e he
    rw [(result os l s t events h run).1] at he
    obtain ⟨fetch, code, read, write, _⟩ :=
      safeTrace os (key (os := os) l s) h.geometry (sliceLength _ _ _) e he
    exact ⟨fetch, code, read, write⟩
  · intro l s events t h run
    have facts := result os l s t events h run
    exact ⟨run.2.1, facts.2.2.1, facts.2.2.2.1, facts.2.2.2.2.1⟩
  · constructor
    · intro l s h
      obtain ⟨t, run, _⟩ := modelExec os l s h
      exact ⟨t, run⟩
    · intro l s events t h run
      have eventsEq := (result os l s t events h run).1
      change events.length ≤ 28 + 9 * ((key (os := os) l s).extent / 2)
      rw [eventsEq]
      exact traceBound _ (sliceLength _ _ _)
  · intro l s events t h run
    exact (result os l s t events h run).1
  · intro l s events t h run
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    rw [(result os l s t events h run).1] at he
    have hp := (safeTrace os _ h.geometry (sliceLength _ _ _) e he).2.2.2.2
    exact if_pos hp

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.SigalgsOk.X86_64
