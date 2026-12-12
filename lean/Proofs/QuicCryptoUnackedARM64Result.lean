import Proofs.QuicCryptoUnackedARM64Loop

namespace Quic.CryptoUnacked.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

private theorem read8_write8_other (m : Memory) (p q : Word) (v : BitVec 8) (out : q ≠ p) :
    (m.write8 p v).read8 q = m.read8 q := by
  simp [Memory.read8, Memory.write8, out]

theorem read8_write64_other (m : Memory) (p q v : Word)
    (outside : ∀ k : Nat, k < 8 → q ≠ p + BitVec.ofNat 64 k) :
    (m.write64 p v).read8 q = m.read8 q := by
  unfold Memory.write64
  rw [read8_write8_other _ _ _ _ (outside 7 (by decide)),
    read8_write8_other _ _ _ _ (outside 6 (by decide)),
    read8_write8_other _ _ _ _ (outside 5 (by decide)),
    read8_write8_other _ _ _ _ (outside 4 (by decide)),
    read8_write8_other _ _ _ _ (outside 3 (by decide)),
    read8_write8_other _ _ _ _ (outside 2 (by decide)),
    read8_write8_other _ _ _ _ (outside 1 (by decide)),
    read8_write8_other _ _ _ _ (outside 0 (by decide))]


private theorem perm_write8 (m : Memory) (a q : Word) (v : BitVec 8) :
    (m.write8 a v).perm q = m.perm q := by
  by_cases eq : q = a
  · subst q
    unfold Memory.perm Memory.write8 Memory.rawPerm
    simp only [ite_true]
    cases h : m.cells a with
    | none => rfl
    | some cell =>
      rcases cell with ⟨p, byte⟩
      cases p <;> rfl
  · simp [Memory.perm, Memory.write8, eq]

theorem perm_write64 (m : Memory) (a q v : Word) :
    (m.write64 a v).perm q = m.perm q := by
  simp [Memory.write64, perm_write8]
theorem canExecWrite (m : Memory) (a v q : Word) (n : Nat) :
    (m.write64 a v).canExec q n = m.canExec q n := by
  unfold Memory.canExec
  induction n generalizing q with
  | zero => rfl
  | succ n ih => simp [Memory.allPerm, perm_write64, ih]

def CodeApart (base a : Address) : Prop :=
  ∀ i < 8, ∀ j < 156, address a i ≠ address base j

theorem imageWrite {m : Memory} {base a value : Address} (img : HasImage base m)
    (apart : CodeApart base a) : HasImage base (m.write64 a value) := by
  intro i
  obtain ⟨align, exec, bytes⟩ := img i
  refine ⟨align, (canExecWrite m a value _ 4).trans exec, ?_⟩
  rw [← bytes]
  have hi : i.val < 39 := i.isLt
  have preserve (j : Nat) (hj : j < 4) :
      (m.write64 a value).read8 (address (site base i.val) j) =
        m.read8 (address (site base i.val) j) := by
    apply read8_write64_other
    intro k hk
    unfold site
    rw [address_add]
    exact (apart k hk (4 * i.val + j) (by omega)).symm
  unfold Memory.read32
  rw [show (m.write64 a value).read8 (site base i.val + 0#64) =
       m.read8 (site base i.val + 0#64) from preserve 0 (by decide)]
  rw [show (m.write64 a value).read8 (site base i.val + 1#64) =
       m.read8 (site base i.val + 1#64) from preserve 1 (by decide),
      show (m.write64 a value).read8 (site base i.val + 2#64) =
       m.read8 (site base i.val + 2#64) from preserve 2 (by decide),
      show (m.write64 a value).read8 (site base i.val + 3#64) =
       m.read8 (site base i.val + 3#64) from preserve 3 (by decide)]

def write (base : Address) (i : Nat) (s : Machine) (a v : Address) : Machine :=
  advanceTo base i (s.setMem (s.mem.write64 a v))

@[simp] theorem reg_write (base : Address) (i : Nat) (s : Machine)
    (a v : Address) (r : BitVec 5) : reg (write base i s a v) r = reg s r := rfl

theorem stepStore {base stop : Address} {s : Machine} {i : Nat} {d r : BitVec 5} {off : Word}
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = store d r off)
    (ready : Ready base stop s) (pc : s.pc = site base i)
    (allowed : s.mem.canWrite (reg s r + off) 8 = true) :
    Walk base stop [writeAt base i (reg s r + off)] s
      (write base (i+1) s (reg s r + off) (reg s d)) := by
  apply atStep (i := ⟨i,hi⟩) ready pc
  · simp [op, observation, store, writeAt, evalAddrMode, pc]
  · rw [op, storeEffect _ _ _ _ _ allowed]
    exact advance base i _ pc

theorem Ready.write {base stop : Address} {s : Machine} (ready : Ready base stop s)
    (i : Nat) {a : Address} (v : Word) (away : CodeApart base a) :
    Ready base stop (ARM64.write base i s a v) :=
  ⟨imageWrite ready.loaded away, ready.live, ready.apart⟩


theorem byteInside {r : Region} (valid : r.Valid) {i : Nat} (off : i < r.size) :
    r.Contains (address r.base i) :=
  Fits.contains (address_fits _ valid i 1 (by decide) (by omega)) (by decide)

theorem codeApart {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s) :
    CodeApart l.actualEntry s.layout.result := by
  intro i hi j hj eq
  have d := h.geometry.2.2.2.1 ⟨l.actualEntry, armImage.length⟩ (by simp [key, publicKey])
  apply d _ (byteInside h.wellFormed.resultValid hi)
  change (Region.mk l.actualEntry armImage.length).Contains (address s.layout.result i)
  rw [eq]
  exact byteInside h.geometry.1 hj

theorem keepLink {s t : Machine} (h : preserved s t) :
    t.readReg64 .lr = s.readReg64 .lr := by
  simp [State.readReg64, h.1 30#5 (by decide)]

def finishTrace (base : Address) (b : Layout) : List Access :=
  [writeAt base 36 b.result, idle base 37, idle base 38]

theorem publish {os : OS} {l : Load os.profile} {call : Guest}
    (h : Loaded os l call) {s : Machine} (ready : Ready l.actualEntry (returnPC l) s)
    (pc : s.pc = site l.actualEntry 36) (mem : s.mem = call.machine.mem)
    (out : reg s 2 = call.layout.result) {best : UInt64} (value : reg s 5 = best.toBitVec)
    (link : s.readReg64 .lr = returnPC l) :
    ∃ t, Walk l.actualEntry (returnPC l) (finishTrace l.actualEntry call.layout) s t ∧
      t.pc = returnPC l ∧ t.status = .Running ∧ reg t 0 = 0 ∧ preserved s t ∧
      t.mem = s.mem.write64 call.layout.result best.toBitVec := by
  let base := l.actualEntry
  let stop := returnPC l
  let s1 := write base 37 s call.layout.result best.toBitVec
  let s2 := put base 38 s1 0 0
  let t := s2.setPC stop
  have addr : reg s 2 + 0 = call.layout.result := by simp; exact out
  have p36 : Walk base stop [writeAt base 36 call.layout.result] s s1 := by
    have allowed : s.mem.canWrite (reg s 2 + 0) 8 = true := by
      rw [addr, mem]
      exact h.writable
    simpa only [addr, value] using stepStore (i := 36) (d := 5) (r := 2) (off := 0)
      (by decide) rfl ready pc allowed
  have r1 : Ready base stop s1 := ready.write 37 _ (codeApart h)
  have p37 : Walk base stop [idle base 37] s1 s2 :=
    stepImm (s := s1) (i := 37) (d := 0) (v := 0) (by decide) rfl r1 rfl
  have p38 : Walk base stop [idle base 38] s2 t :=
    stepReturn (s := s2) (i := 38) (by decide) rfl (r1.put ..) (pc_put ..) (by
      rw [keepLink (preserved_put base 38 s1 0 _ (by decide))]
      exact link)
  refine ⟨t, p36.append (p37.append p38), rfl, ready.live, ?_, ?_, rfl⟩
  · change reg s2 0#5 = _
    simp [s2]
  · have abi1 : preserved s s1 := ⟨fun _ _ => rfl, rfl⟩
    exact preserved_trans abi1
      (preserved_trans (preserved_put base 38 s1 0 _ (by decide)) ⟨fun _ _ => rfl, rfl⟩)

def entireTrace (k : Public) : List Access :=
  setupTrace k.entry k.layout ++
    (if k.layout.count = 0 then []
    else ringStartTrace k.entry k.layout ++ recordsTrace k.entry k.layout 0 k.records) ++
    finishTrace k.entry k.layout

theorem replay {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s) :
    ∃ t, Executes l.actualEntry (returnPC l) (entireTrace (key (os := os) l s)) s.machine t ∧
      t.pc = returnPC l ∧ t.status = .Running ∧ reg t 0 = 0 ∧ preserved s.machine t ∧
      t.mem = s.machine.mem.write64 s.layout.result (expected s.layout s.sent s.slots).toBitVec := by
  obtain ⟨a, init, ready, pc, memory, regs, known⟩ := setup h
  by_cases empty : s.layout.count = 0
  · have atExit : a.pc = site l.actualEntry 36 := by simpa [empty] using pc
    obtain ⟨t, tail, returned, live, status, abi, wrote⟩ :=
      publish h ready atExit memory regs.result regs.best ((keepLink known).trans h.link)
    refine ⟨t, ?_, returned, live, status, preserved_trans known abi, ?_⟩
    · simpa [entireTrace, key, publicKey, empty] using (init.append tail).execute returned
    · simpa [memory, expected, occupied, empty, firstUnacked] using wrote
  · have atRing : a.pc = site l.actualEntry 7 := by simpa [empty] using pc
    have nonempty : 0 < s.layout.count := by omega
    obtain ⟨b, ring, rdy, at13, noStore, ringRegs, keeps⟩ :=
      ringSetup h ready atRing memory regs nonempty
    have start : b.pc = site l.actualEntry (if 0 = s.layout.count then 36 else 13) := by
      simpa [show 0 ≠ s.layout.count from by omega] using at13
    obtain ⟨u, scan, readable, at36, memScan, final, abiScan⟩ :=
      scanRecords h _ (j := 0) List.drop_zero (Nat.zero_le _) rdy start
        (noStore.trans memory) ringRegs
    have preservedU := preserved_trans known (preserved_trans keeps abiScan)
    have memU := memScan.trans (noStore.trans memory)
    obtain ⟨t, tail, returned, live, status, abi, wrote⟩ :=
      publish h readable at36 memU final.result final.best ((keepLink preservedU).trans h.link)
    refine ⟨t, ?_, returned, live, status, preserved_trans preservedU abi, ?_⟩
    · simpa [entireTrace, key, publicKey, empty, List.append_assoc] using
        (init.append (ring.append (scan.append tail))).execute returned
    · simpa only [memU, expected, firstUnacked] using wrote

theorem allResults (os : OS) : Across (registered os) fun l s es t =>
    es = entireTrace (key (os := os) l s) ∧
    t.machine.pc = returnPC l ∧ t.machine.status = .Running ∧ reg t.machine 0 = 0 ∧
    preserved s.machine t.machine ∧
    t.machine.mem = s.machine.mem.write64 s.layout.result (expected s.layout s.sent s.slots).toBitVec := by
  intro l s es t h r
  obtain ⟨m, rfl, actual⟩ := r
  obtain ⟨computed, run, facts⟩ := replay h
  obtain ⟨trace, machine⟩ := deterministic actual run
  exact ⟨trace, machine.symm ▸ facts⟩

end Quic.CryptoUnacked.ARM64
