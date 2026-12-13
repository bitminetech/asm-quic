import Proofs.QuicDerIntGetRISCV64Setup

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.DerIntGet.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def loopTrace (one : Nat → List Access) (j : Nat) : Nat → List Access
  | 0 => []
  | n+1 => one j ++ loopTrace one (j+1) n

def zeroTrace (p : Public) (j : Nat) : List Access :=
  [writeAt p.entry 176 (address p.magnitude j) 1,
    event p.entry 180, event p.entry 184, event p.entry 188]

def copyTrace (p : Public) (j : Nat) : List Access :=
  [readAt p.entry 192 (address p.input (p.copyOffset+j)) 1,
    writeAt p.entry 196 (address p.magnitude (p.zeroCount+j)) 1,
    event p.entry 200, event p.entry 204, event p.entry 208, event p.entry 212]

def valueAt {s : Guest} (p : Public) (i : Nat) : BitVec 8 :=
  if i < p.zeroCount then 0
  else liveByte s s.machine (address p.input (p.copyOffset + (i-p.zeroCount)))

def PublishedBytes {l s} (h : Loaded l s) (m before : RAMMachine) (n : Nat) : Prop :=
  (∀ i < n, liveByte s m (address (key l s).magnitude i) = valueAt (s := s) (key l s) i) ∧
  ∀ a, ¬ (region (key l s).magnitude n).Contains a → liveByte s m a = liveByte s before a

theorem publishedStep {l s} (h : Loaded l s) {m before t : RAMMachine} {i : Nat}
    (within : i < s.extents.magnitude) (inv : PublishedBytes h m before i)
    (effect : liveByte s t = liveByte s (patchMagnitude l s m i (valueAt (s := s) (key l s) i))) :
    PublishedBytes h t before (i+1) := by
  have val : (region (key l s).magnitude (i+1)).Valid := valid_mono (by omega) h.geometry.magnitudeValid
  constructor
  · intro j hj
    change liveByte s t (address (key l s).magnitude j) = _
    rw [effect, readMagnitudePatch h m _ _ within]
    by_cases same : j = i
    · subst j
      simp
    · have neq : address (key l s).magnitude j ≠ address (key l s).magnitude i := by
        intro e
        have nat := congrArg BitVec.toNat e
        rw [add_toNat _ val hj, add_toNat _ val (by omega)] at nat
        exact same (by omega)
      rw [if_neg neq]
      exact inv.1 j (by omega)
  · intro q outside
    rw [effect, readMagnitudePatch h m _ _ within]
    have neq : q ≠ address (key l s).magnitude i := by
      intro eq
      exact outside (eq.symm ▸ contains_of_index (key l s).magnitude val (by omega))
    rw [if_neg neq]
    apply inv.2
    intro old
    apply outside
    have old' : (key l s).magnitude.toNat ≤ q.toNat ∧
        q.toNat < (key l s).magnitude.toNat + i := old
    exact ⟨old'.1, by change q.toNat < (key l s).magnitude.toNat + (i+1); omega⟩

theorem setupBytes {l s} (h : Loaded l s) (m before : RAMMachine)
    (eq : liveByte s m = liveByte s before) : PublishedBytes h m before 0 :=
  ⟨fun _ hi => False.elim (by omega), fun q _ => congrFun eq q⟩

theorem signedOne (x : Nat) (pos : x > 0) (small : x < 2^64) :
    BitVec.ofNat 64 x + sign_extend (m := 64) (-1#12) = BitVec.ofNat 64 (x-1) := by
  change BitVec.ofNat 64 x + (-1#64) = _
  rw [← BitVec.sub_eq_add_neg]
  exact wordSub small (by omega)

theorem loopBranch {n yes no : Nat} (small : n < 2^64) :
    (if branchTest .BNE (BitVec.ofNat 64 n) 0 then yes else no) =
      (if n = 0 then no else yes) := by
  by_cases z : n = 0 <;> simp [branchNe, wordNat small, z]

theorem zeroLoop {l s} (h : Loaded l s) (p := key l s) (same : p = key l s := by rfl)
    (fit : 32 ≤ s.extents.magnitude) (zBound : p.zeroCount ≤ 32)
    (before : RAMMachine) (n j : Nat) (sum : j+n = p.zeroCount)
    {m : RAMMachine} {f : Assignment}
    (run : Located l s m (if n = 0 then 192 else 176) f)
    (ptr : f .x13 = address p.magnitude j) (remaining : f .x15 = BitVec.ofNat 64 n)
    (bytes : PublishedBytes h m before j) :
    ∃ t q, Executes (loopTrace (zeroTrace p) j n) m t ∧ Located l s t 192 q ∧
      q .x10 = f .x10 ∧ q .x13 = address p.magnitude p.zeroCount ∧ q .x16 = f .x16 ∧
      PublishedBytes h t before p.zeroCount ∧
      {t with regs := m.regs, mem := m.mem} = m := by
  subst p
  induction n generalizing j m f with
  | zero =>
    have endOfZeros : j = (key l s).zeroCount := by omega
    exact ⟨m, f, .stop _, run, rfl, by simpa [endOfZeros] using ptr, rfl,
      endOfZeros ▸ bytes, by cases m <;> rfl⟩
  | succ n ih =>
    have at176 : Located l s m 176 f := run
    have jFit : j < s.extents.magnitude := by omega
    obtain ⟨w, store, at180, wr, cw⟩ := (at176.storeMagnitude h none .zero j jFit ptr).finished
    have val : valueAt (s := s) (key l s) j = 0 := by simp [valueAt, show j < (key l s).zeroCount from by omega]
    have jBytes : PublishedBytes h w before (j+1) := by
      apply publishedStep h jFit bytes
      simpa [rvOperand, val] using wr
    have immOne : sign_extend (m := 64) (1#12) = 1#64 := by decide
    have minus : BitVec.ofNat 64 (n+1) + sign_extend (m := 64) (4095#12) = BitVec.ofNat 64 n := by
      exact signedOne (n+1) (by omega) (by omega)
    have advance := (at180.add h .x13 (some .x13) 1 .i180 (by decide)).append fun a =>
      a.add h .x15 (some .x15) (-1) .i184 (by decide)
    have branch := advance.append fun a => a.branch h (some .x15) none .BNE
      (dest := 176) (j := if n = 0 then 192 else 176) .i188 (by
        have simple := loopBranch (n := n) (yes := 176) (no := 192) (by omega)
        simpa [Assignment.set, rvOperand, remaining, minus] using simple)
    obtain ⟨u, steps, au, mu, cu⟩ := branch.finished
    have bb : PublishedBytes h u before (j+1) := by
      constructor
      · intro i hi
        have eq := jBytes.1 i hi
        unfold liveByte at *
        rwa [mu]
      · intro x hx
        have eq := jBytes.2 x hx
        unfold liveByte at *
        rwa [mu]
    obtain ⟨t, q, rest, qt, t10, t13, t16, tb, ct⟩ := ih (j+1) au
      (by simp [Assignment.set, rvOperand, remaining, minus]) bb (by omega)
      (by simp [Assignment.set, rvOperand, immOne, ptr, nextAddress])
    refine ⟨t, q, ?_, qt, ?_, t13, ?_, tb, overrideControl cw (overrideControl cu ct)⟩
    · simpa [loopTrace, zeroTrace, List.append_assoc] using store.append (steps.append rest)
    · simpa [Assignment.set] using t10
    · simpa [Assignment.set] using t16

theorem copyLoop {l s} (h : Loaded l s) (p := key l s) (same : p = key l s := by rfl)
    (fit : 32 ≤ s.extents.magnitude) (total : p.zeroCount+p.copyCount = 32)
    (inputFit : p.copyOffset+p.copyCount ≤ s.extents.input)
    (before : RAMMachine) (n j : Nat) (sum : j+n = p.copyCount)
    {m : RAMMachine} {f : Assignment}
    (run : Located l s m (if n = 0 then 216 else 192) f)
    (src : f .x10 = address p.input (p.copyOffset+j))
    (dst : f .x13 = address p.magnitude (p.zeroCount+j))
    (remaining : f .x16 = BitVec.ofNat 64 n)
    (bytes : PublishedBytes h m before (p.zeroCount+j)) :
    ∃ t q, Executes (loopTrace (copyTrace p) j n) m t ∧ Located l s t 216 q ∧
      PublishedBytes h t before 32 ∧ {t with regs := m.regs, mem := m.mem} = m := by
  subst p
  induction n generalizing j m f with
  | zero =>
    have n32 : (key l s).zeroCount+j = 32 := by omega
    exact ⟨m, f, .stop _, run, n32 ▸ bytes, by cases m <;> rfl⟩
  | succ n ih =>
    have at192 : Located l s m 192 f := run
    have readFit : (key l s).copyOffset+j < s.extents.input := by omega
    have writeFit : (key l s).zeroCount+j < s.extents.magnitude := by omega
    have immZero : sign_extend (m := 64) (0#12) = 0#64 := by decide
    obtain ⟨a, rd, at196, m196, c196⟩ := (at192.input h .x5 ((key l s).copyOffset+j) .copy
      (by decide) readFit (by rw [src]; change _ + sign_extend (m := 64) (0#12) = _; rw [immZero, BitVec.add_zero])).finished
    obtain ⟨b, wr, at200, written, c200⟩ := (at196.storeMagnitude h (some .x5) .copy
      ((key l s).zeroCount+j) writeFit (by simpa [Assignment.set] using dst)).finished
    have bv : valueAt (s := s) (key l s) ((key l s).zeroCount+j) =
        liveByte s s.machine (address (key l s).input ((key l s).copyOffset+j)) := by
      simp [valueAt, show ¬(key l s).zeroCount+j < (key l s).zeroCount from by omega]
    have val (v : BitVec 8) : (v.zeroExtend 64).truncate 8 = v := by
      simp [BitVec.truncate, BitVec.zeroExtend]
    have newBytes : PublishedBytes h b before ((key l s).zeroCount+j+1) := by
      apply publishedStep h writeFit bytes
      rw [written]
      simp [rvOperand, Assignment.set, val, bv]
      unfold liveByte patchMagnitude patchRAM
      rw [m196]
    have immOne : sign_extend (m := 64) (1#12) = 1#64 := by decide
    have minus : BitVec.ofNat 64 (n+1) + sign_extend (m := 64) (4095#12) = BitVec.ofNat 64 n := by
      exact signedOne (n+1) (by omega) (by omega)
    have inc := ((at200.add h .x10 (some .x10) 1 .i200 (by decide)).append fun c =>
      c.add h .x13 (some .x13) 1 .i204 (by decide)).append fun c =>
      c.add h .x16 (some .x16) (-1) .i208 (by decide)
    have branch := inc.append fun c => c.branch h (some .x16) none .BNE
      (dest := 192) (j := if n = 0 then 216 else 192) .i212 (by
        have simple := loopBranch (n := n) (yes := 192) (no := 216) (by omega)
        simpa [Assignment.set, rvOperand, remaining, minus] using simple)
    obtain ⟨u, steps, au, mu, cu⟩ := branch.finished
    have ub : PublishedBytes h u before ((key l s).zeroCount+(j+1)) := by
      rw [← Nat.add_assoc]
      constructor
      · intro i hi
        have eq := newBytes.1 i hi
        unfold liveByte at *
        rwa [mu]
      · intro x hx
        have eq := newBytes.2 x hx
        unfold liveByte at *
        rwa [mu]
    obtain ⟨t, q, rest, qt, tb, ct⟩ := ih (j+1) au
      (by simp [Assignment.set, rvOperand, remaining, minus]) (by omega)
      (by simp [Assignment.set, rvOperand, immOne, src, nextAddress, Nat.add_assoc])
      (by simp [Assignment.set, rvOperand, immOne, dst, nextAddress, Nat.add_assoc]) ub
    refine ⟨t, q, ?_, qt, tb, overrideControl c196 (overrideControl c200 (overrideControl cu ct))⟩
    simpa [loopTrace, copyTrace, List.append_assoc] using rd.append (wr.append (steps.append rest))

end Quic.DerIntGet.RISCV64
