import Proofs.QuicAlpnLibp2pARM64Execution
import Proofs.QuicAlpnLibp2pBaseline
import Std.Tactic.BVDecide

namespace Quic.AlpnLibp2p.ARM64

open Arm64
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load)

private theorem observePC (i : Instr) (s : State) : (observe i s).pc = s.pc := by
  cases i <;> rfl

private theorem uniqueReturn {base ret : Address} {s t u : State} {events other : List Access}
    (one : Executes base events s t)
    (two : Executes base other s u)
    (onePC : t.pc = ret) (twoPC : u.pc = ret)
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

private theorem storeRead (m : Memory) (p : Address) (v : BitVec 64) :
    (m.write64 p v).read64 p = v := by
  have atByte {m : Memory} {p : Address} {v : BitVec 8} :
      (m.write8 p v).read8 p = v := by
    simp [Memory.write8, Memory.read8]
  have other {m : Memory} {p a : Address} {v : BitVec 8} (apart : a ≠ p) :
      (m.write8 p v).read8 a = m.read8 a := by
    simp [Memory.write8, Memory.read8, apart]
  have apart (i j : BitVec 64) (h : i ≠ j) : p + i ≠ p + j := by
    intro a
    exact h (by bv_omega)
  simp only [Memory.read64, Memory.write64]
  repeat first
    | rw [atByte]
    | rw [other (apart _ _ (by decide))]
  bv_normalize




private theorem modelExec (os : OS) (l : Load os.profile) (s : State) (h : Loaded os l s) :
    ∃ t, (registered os).run l s (trace (key (os := os) l s)) t ∧
      span t = 0 ∧ t.status = .Running ∧ Frame s t ∧
      t.mem = s.mem.write64 (key (os := os) l s).output (reference (key (os := os) l s).bytes).2 := by
  let p := key (os := os) l s
  obtain ⟨rows, t, head, indices, events, ret, status, mem⟩ := checkedPlan os l s h
  have safe (e : Access) (he : e ∈ trace p) : Safe os p e :=
    safeTrace os p h.geometry (sliceLength _ _ _) e he
  have safeRows (e : Access) (he : e ∈ rows.map Prod.snd) : Safe os p e :=
    safe e (events ▸ he)
  have run := executePlan os p h.geometry rows indices s t head h.live h.image safeRows
  rw [events] at run
  have frame := planFrame p.entry rows s t indices head
  have live : t.status = .Running := (congrArg State.status frame.2).trans h.live
  refine ⟨t, ⟨run, ret, ?_⟩, status, live, frame, mem⟩
  intro e he eq
  have ⟨positive, code, _⟩ := safe e he
  apply h.returnOutside
  have size : imageExtent os.profile = 200 := by cases os <;> rfl
  change p.entry.toNat ≤ e.pc.toNat ∧ e.pc.toNat + e.fetch ≤ p.entry.toNat + imageExtent os.profile at code
  rw [size, eq] at code
  change p.entry.toNat ≤ (callReturn l).toNat ∧ (callReturn l).toNat < p.entry.toNat + 200
  omega

private theorem result (os : OS) (l : Load os.profile) (s t : State) (events : List Access)
    (h : Loaded os l s) (run : (registered os).run l s events t) :
    events = trace (key (os := os) l s) ∧ span t = 0 ∧ t.status = .Running ∧ Frame s t ∧
      t.mem = s.mem.write64 (key (os := os) l s).output (reference (key (os := os) l s).bytes).2 := by
  obtain ⟨u, exec, stat, live, frame, mem⟩ := modelExec os l s h
  obtain ⟨rfl, rfl⟩ := uniqueReturn run.1 exec.1 run.2.1 exec.2.1 run.2.2 exec.2.2
  exact ⟨rfl, stat, live, frame, mem⟩

private theorem baseline (os : OS) : Quic.Baseline.Equal (requirements (registered os)) := by
  apply completed
  · intro l s events t h run
    exact (result os l s t events h run).2.1
  · intro l s events t h run
    let p := key (os := os) l s
    have mem := (result os l s t events h run).2.2.2.2
    change t.mem.read64 p.output = (reference p.bytes).2 ∧
      (∀ a, ¬ (region p.output 8).Contains a → t.mem.read8 a = s.mem.read8 a) ∧
      ∀ a, t.mem.perm a = s.mem.perm a
    rw [mem]
    refine ⟨storeRead _ _ _, ?_, fun a => permWrite _ _ a _⟩
    intro a outside
    unfold Memory.read8
    rw [storeOther]
    intro i hi eq
    exact outside (eq ▸ addressInside _ _ _ h.geometry.outputValid hi)
  · intro l s events t h run e he
    rw [(result os l s t events h run).1] at he
    obtain ⟨fetch, code, read, write, _⟩ :=
      safeTrace os (key (os := os) l s) h.geometry (sliceLength _ _ _) e he
    exact ⟨fetch, code, read, write⟩
  · intro l s events t h run
    have facts := result os l s t events h run
    exact ⟨run.2.1, facts.2.2.1, facts.2.2.2.1⟩
  · constructor
    · intro l s h
      obtain ⟨t, run, _⟩ := modelExec os l s h
      exact ⟨t, run⟩
    · intro l s events t h run
      have eventsEq := (result os l s t events h run).1
      change events.length ≤ 25 + 30 * ((key (os := os) l s).extent / 2)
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

end Quic.AlpnLibp2p.ARM64
