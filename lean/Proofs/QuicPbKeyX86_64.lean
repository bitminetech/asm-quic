import Std.Tactic.BVDecide
import Proofs.QuicPbKeyX86_64Walk
import Proofs.QuicPbKeyX86_64Arithmetic

set_option maxHeartbeats 500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 80

namespace Quic.PbKey.X86_64
open X86
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load)

private def specMemory (p : Public) (m : Mem) : Mem :=
  match p.required.2 with
  | none => m
  | some (tag, start, stop) =>
    ((m.writeSize .q p.output tag).writeSize .q (address p.output 8) start).writeSize .q (address p.output 16) stop

private def along (base : Address) (s : Cpu) (rows : List (Nat × Location)) : Cpu :=
  rows.foldl (fun s row => scalar base s (index row)) s

private theorem wordOfByte (a : BitVec 8) : BitVec.ofNat 64 a.toNat = a.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth]

private theorem modelPlan (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s) :
    let p := key (os := os) l s
    let rows := traceSites p.route
    let t := along p.entry s rows
    Plan p.entry p rows s t ∧ t.rip = callReturn l ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.regs.rax = p.required.1 ∧ t.mem = specMemory p s.mem := by
  let p := key (os := os) l s
  let n := extent s
  let x := fun j => s.mem.read (address s.regs.rdi j)
  change Plan l.actualEntry p (traceSites p.route) s (along l.actualEntry s (traceSites p.route)) ∧
    (along l.actualEntry s (traceSites p.route)).rip = callReturn l ∧
    (along l.actualEntry s (traceSites p.route)).ms = none ∧
    (along l.actualEntry s (traceSites p.route)).regs.rsp = s.regs.rsp + 8 ∧
    (along l.actualEntry s (traceSites p.route)).regs.rax = p.required.1 ∧
    (along l.actualEntry s (traceSites p.route)).mem = specMemory p s.mem
  have ex : p.extent = n.toNat := rfl
  have hdr (j : Nat) (hj : j < min n.toNat 4) : byte p.header j = UInt8.ofBitVec (x j) :=
    slice_get _ _ _ _ hj
  have nEq : s.mem.readSize .q s.regs.rsi = n := rfl
  have pc := h.pc
  have live := h.live
  have ret := h.returnWord
  have canonicalRet := h.canonical
  have read0 : s.mem.read s.regs.rdi = x 0 := by simp [x, address]
  have read1 : s.mem.read (s.regs.rdi + 1#64) = x 1 := rfl
  have read2 : s.mem.read (s.regs.rdi + 2#64) = x 2 := rfl
  have read3 : s.mem.read (s.regs.rdi + 3#64) = x 3 := rfl
  have byteNat (b : BitVec 8) : (b.setWidth 64).toNat = b.toNat := by
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have := b.isLt; omega)
  have stackSize : os.profile.stack = 8 := by cases os <;> rfl
  have preserveStack (m : Mem) (k : Nat) (hk : k + 8 ≤ 24) (v : Address) :
      (m.writeSize .q (address s.regs.rdx k) v).readSize .q s.regs.rsp =
        m.readSize .q s.regs.rsp := by
    apply wordOther
    intro j hj i hi eq
    have stack := address_inside p.stack os.profile.stack j h.geometry.stackValid (by omega)
    have pattern := address_inside p.output 24 (k+i) h.geometry.outputValid (by omega)
    have atOutput : address p.output (k+i) = address (address s.regs.rdx k) i := by
      simp [p, key, address, BitVec.ofNat_add, BitVec.add_assoc]
    rw [atOutput, ← eq] at pattern
    exact h.geometry.separatedStack _ pattern stack
  have addr0 (m : Mem) (v : Address) : (m.writeSize .q s.regs.rdx v).readSize .q s.regs.rsp =
      m.readSize .q s.regs.rsp := by simpa [address] using preserveStack m 0 (by decide) v
  have addr8 (m : Mem) (v : Address) : (m.writeSize .q (s.regs.rdx + 8#64) v).readSize .q s.regs.rsp =
      m.readSize .q s.regs.rsp := by simpa only [address] using preserveStack m 8 (by decide) v
  have addr16 (m : Mem) (v : Address) : (m.writeSize .q (s.regs.rdx + 16#64) v).readSize .q s.regs.rsp =
      m.readSize .q s.regs.rsp := by simpa only [address] using preserveStack m 16 (by decide) v
  have located r (hr : p.route = r) :
      p.required = match r with
        | .accepted => (0, some (BitVec.ofNat 64 (byte p.header 1).toNat, 4,
            BitVec.ofNat 64 (byte p.header 3).toNat))
        | _ => (2, none) := by
    unfold Public.required required
    unfold Public.route at hr
    rw [hr]
    cases r <;> rfl
  by_cases short : n.toNat < 4
  · have path : p.route = .short := by simp [Public.route, ex, route, short]
    rw [path]
    simp only [specMemory, located _ path]
    simp only [Plan, along, traceSites, List.foldl_cons, List.foldl_nil, index]
    simp [scalar, encodings, List.getElem?_cons_succ, List.getElem?_cons_zero, observe, pc,
      address, observedAt, event, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Regs.set,
      p, key, atPC, reg, write, byteWord, cmp, logical, branch, store, returned, subtract,
      nEq, ret, live, canonicalRet, addr0, addr8, addr16, read0, read1, read2, read3,
      byteNat, short]
  · have b0 := hdr 0 (by omega)
    have b1 := hdr 1 (by omega)
    have b2 := hdr 2 (by omega)
    have b3 := hdr 3 (by omega)
    have subNat : (18446744073709551612 + n.toNat) % 18446744073709551616 = n.toNat - 4 := by
      have h := n.isLt
      omega
    by_cases kt : (x 0).toNat = 8
    · by_cases kv : (x 1).toNat < 128
      · by_cases dt : (x 2).toNat = 18
        · by_cases dv : (x 3).toNat < 128
          · by_cases fit : n.toNat - 4 = (x 3).toNat
            · have path : p.route = .accepted := by
                simp [Public.route, route, ex, b0, b1, b2, b3, short, kt, kv, dt, dv, fit]
              rw [path]
              simp only [specMemory, located _ path, b1, b3, wordOfByte]
              simp only [Plan, along, traceSites, List.foldl_cons, List.foldl_nil, index]
              simp [scalar, encodings, List.getElem?_cons_succ, List.getElem?_cons_zero, observe, pc,
                address, observedAt, event, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Regs.set,
                p, key, atPC, reg, write, byteWord, cmp, logical, branch, store, returned, subtract,
                nEq, ret, live, canonicalRet, addr0, addr8, addr16, read0, read1, read2, read3,
                byteNat, subNat, short, kt, kv, dt, dv, fit]
            · have path : p.route = .dataExtent := by
                simp [Public.route, route, ex, b0, b1, b2, b3, short, kt, kv, dt, dv, fit]
              rw [path]
              simp only [specMemory, located _ path]
              simp only [Plan, along, traceSites, List.foldl_cons, List.foldl_nil, index]
              simp [scalar, encodings, List.getElem?_cons_succ, List.getElem?_cons_zero, observe, pc,
                address, observedAt, event, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Regs.set,
                p, key, atPC, reg, write, byteWord, cmp, logical, branch, store, returned, subtract,
                nEq, ret, live, canonicalRet, addr0, addr8, addr16, read0, read1, read2, read3,
                byteNat, subNat, short, kt, kv, dt, dv, fit]
          · have path : p.route = .dataVarint := by
              simp [Public.route, route, ex, b0, b1, b2, b3, short, kt, kv, dt, dv]
            rw [path]
            simp only [specMemory, located _ path]
            simp only [Plan, along, traceSites, List.foldl_cons, List.foldl_nil, index]
            simp [scalar, encodings, List.getElem?_cons_succ, List.getElem?_cons_zero, observe, pc,
              address, observedAt, event, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Regs.set,
              p, key, atPC, reg, write, byteWord, cmp, logical, branch, store, returned, subtract,
              nEq, ret, live, canonicalRet, addr0, addr8, addr16, read0, read1, read2, read3,
              byteNat, subNat, short, kt, kv, dt, dv]
        · have path : p.route = .dataTag := by
            simp [Public.route, route, ex, b0, b1, b2, b3, short, kt, kv, dt]
          rw [path]
          simp only [specMemory, located _ path]
          simp only [Plan, along, traceSites, List.foldl_cons, List.foldl_nil, index]
          simp [scalar, encodings, List.getElem?_cons_succ, List.getElem?_cons_zero, observe, pc,
            address, observedAt, event, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Regs.set,
            p, key, atPC, reg, write, byteWord, cmp, logical, branch, store, returned, subtract,
            nEq, ret, live, canonicalRet, addr0, addr8, addr16, read0, read1, read2, read3,
            byteNat, subNat, short, kt, kv, dt]
      · have path : p.route = .typeVarint := by
          simp [Public.route, route, ex, b0, b1, b2, b3, short, kt, kv]
        rw [path]
        simp only [specMemory, located _ path]
        simp only [Plan, along, traceSites, List.foldl_cons, List.foldl_nil, index]
        simp [scalar, encodings, List.getElem?_cons_succ, List.getElem?_cons_zero, observe, pc,
          address, observedAt, event, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Regs.set,
          p, key, atPC, reg, write, byteWord, cmp, logical, branch, store, returned, subtract,
          nEq, ret, live, canonicalRet, addr0, addr8, addr16, read0, read1, read2, read3,
          byteNat, subNat, short, kt, kv]
    · have path : p.route = .typeTag := by
        simp [Public.route, route, ex, b0, b1, b2, b3, short, kt]
      rw [path]
      simp only [specMemory, located _ path]
      simp only [Plan, along, traceSites, List.foldl_cons, List.foldl_nil, index]
      simp [scalar, encodings, List.getElem?_cons_succ, List.getElem?_cons_zero, observe, pc,
        address, observedAt, event, readAt, writeAt, Ea.addr, Ea.offset, Regs.get, Regs.set,
        p, key, atPC, reg, write, byteWord, cmp, logical, branch, store, returned, subtract,
        nEq, ret, live, canonicalRet, addr0, addr8, addr16, read0, read1, read2, read3,
        byteNat, subNat, short, kt]

private theorem outputOfSpec (p : Public) (m : Mem) (g : (region p.output 24).Valid) :
    let written := specMemory p m
    (match p.required.2 with
      | some (tag, start, stop) => written.readSize .q p.output = tag ∧
          written.readSize .q (address p.output 8) = start ∧
          written.readSize .q (address p.output 16) = stop
      | none => written.read = m.read) ∧
    (∀ a, ¬ (region p.output 24).Contains a → written.read a = m.read a) ∧
    True := by
  have sum (a b : Nat) : address (address p.output a) b = address p.output (a+b) := by
    simp [address, BitVec.ofNat_add, BitVec.add_assoc]
  have separate (a b : Nat) (ha : a + 8 ≤ 24) (hb : b + 8 ≤ 24)
      (gap : a + 8 ≤ b ∨ b + 8 ≤ a) :
      ∀ i < 8, ∀ j < 8, address (address p.output a) i ≠ address (address p.output b) j := by
    intro i hi j hj eq
    rw [sum, sum] at eq
    have e := congrArg BitVec.toNat eq
    rw [address_nat_inside _ _ _ g (by omega : a+i < 24),
      address_nat_inside _ _ _ g (by omega : b+j < 24)] at e
    omega
  have stable (a off : Nat) (h : off + 8 ≤ 24) (q : Address)
      (hq : ¬ (region p.output 24).Contains q) (m : Mem) (v : BitVec 64) :
      (m.writeSize .q (address p.output off) v).read q = m.read q := by
    apply memoryOther
    intro i hi e
    change i < 8 at hi
    rw [sum] at e
    exact hq (e ▸ address_inside _ _ _ g (by omega))
  cases out : p.required.2 with
  | none => simp [specMemory, out]
  | some w =>
    rcases w with ⟨tag, start, stop⟩
    simp only [specMemory, out]
    refine ⟨⟨?_, ?_, roundtrip_readSize_writeSize_q _ _ _⟩, ?_, True.intro⟩
    · have one := separate 0 8 (by decide) (by decide) (by decide)
      have two := separate 0 16 (by decide) (by decide) (by decide)
      simp [address] at one two
      rw [wordOther _ _ _ _ (by simpa [address] using two),
        wordOther _ _ _ _ (by simpa [address] using one), roundtrip_readSize_writeSize_q]
    · rw [wordOther _ _ _ _ (separate 8 16 (by decide) (by decide) (by decide)), roundtrip_readSize_writeSize_q]
    · intro q hq
      rw [stable 0 16 (by decide) q hq, stable 0 8 (by decide) q hq]
      simpa [address] using stable 0 0 (by decide) q hq m tag

private theorem modelExec (os : OS) (l : Load os.profile) (s : Cpu) (h : Loaded os l s) :
    ∃ t, (registered os).run l s (trace (key (os := os) l s)) t ∧
      t.regs.rax = (key (os := os) l s).required.1 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ Frame s t ∧
      t.mem = specMemory (key (os := os) l s) s.mem := by
  let p := key (os := os) l s
  let rows := traceSites (p.route)
  let t := along p.entry s rows
  obtain ⟨plan, ret, live, sp, status, mem⟩ := modelPlan os l s h
  have valid : SitesValid rows := routeSitesValid _
  have extent : imageExtent os.profile = 85 := by cases os <;> rfl
  obtain ⟨run, frame⟩ := planExec os p h.geometry rows s t valid plan h.codeCanonical h.image
  refine ⟨t, ⟨run, ret, ?_⟩, status, live, sp, frame, mem⟩
  intro e member eq
  apply h.returnOutside
  rw [← eq, ← extent]
  exact (traceSafe os p h.geometry e member).1

private theorem baseline (os : OS) : Quic.Baseline.Equal (requirements (registered os)) := by
  let m := registered os
  have result (l : Load os.profile) (s t : Cpu) (events : List Access)
      (h : Loaded os l s) (run : m.run l s events t) :
      t.regs.rax = (key (os := os) l s).required.1 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ Frame s t ∧
      t.mem = specMemory (key (os := os) l s) s.mem ∧
      events = trace (key (os := os) l s) := by
    obtain ⟨u, eval, status, live, sp, frame, mem⟩ := modelExec os l s h
    obtain ⟨eq, eqTrace⟩ := uniqueReturn run.1 eval.1 run.2.1 eval.2.1 run.2.2 eval.2.2
    subst t
    exact ⟨status, live, sp, frame, mem, eqTrace⟩
  have ref (l : Load os.profile) (s : Cpu) (_ : Loaded os l s) :
      results m s = (key (os := os) l s).required :=
    reference_slice s.mem.read s.regs.rdi (extent s).toNat
  apply completed m
  · intro l s t h run
    change t.regs.rax = (results m s).1
    rw [ref l s h]
    exact (result l s t _ h run).1
  · intro l s t h run
    let p := key (os := os) l s
    have mem := (result l s t _ h run).2.2.2.2.1
    have outcome := outputOfSpec p s.mem h.geometry.outputValid
    rw [← mem] at outcome
    change (match (results m s).2 with
      | some (k, i, n) => _
      | none => _) ∧ _ ∧ _
    rw [ref l s h]
    exact outcome
  · intro l s h e member
    obtain ⟨code, read, write, _⟩ := traceSafe os (key (os := os) l s) h.geometry e member
    exact ⟨code, read, write⟩
  · intro l s t h run
    have status := result l s t _ h run
    exact ⟨run.2.1, status.2.1, status.2.2.1, status.2.2.2.1⟩
  · constructor
    · intro l s h
      obtain ⟨t, run, _⟩ := modelExec os l s h
      exact ⟨t, run⟩
    · intro l s h
      let p := key (os := os) l s
      change (trace p).length ≤ 23
      unfold trace
      rw [List.length_map]
      cases p.route
      all_goals decide +kernel
  · exact ref
  · intro l s t events h run
    exact (result l s t events h run).2.2.2.2.2
  · intro l s h
    apply List.filterMap_eq_nil_iff.mpr
    intro e member
    exact if_pos (traceSafe os (key (os := os) l s) h.geometry e member).2.2.2

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.PbKey.X86_64
