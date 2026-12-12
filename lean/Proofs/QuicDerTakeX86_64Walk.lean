import Proofs.QuicDerTakeX86_64Steps
import Proofs.QuicDerTakeBaseline
import Proofs.QuicDerTakeReference

set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Quic.DerTake.X86_64
open X86
open Quic.Baseline (Address)
private abbrev Word := BitVec 64

private theorem frameTrans {s t u : Cpu} (st : Frame s t) (tu : Frame t u) : Frame s u := by
  refine ⟨fun r a b c d e f g h => (tu.1 r a b c d e f g h).trans (st.1 r a b c d e f g h),
    tu.2.1.trans st.2.1, tu.2.2.1.trans st.2.2.1, ?_⟩
  have h := congrArg (fun t : Cpu =>
      {t with regs := s.regs, rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle}) tu.2.2.2
  exact h.trans st.2.2.2

theorem memoryOther (m : Mem) (p q v : Word) (n : Nat)
    (apart : ∀ i, i < n → q ≠ address p i) : (m.writeN p v n).read q = m.read q := by
  induction n generalizing m p v with
  | zero => rfl
  | succ n ih =>
    unfold Mem.writeN
    rw [ih]
    · apply Mem.read_write_ne
      simpa [address] using apart 0 (by omega)
    · intro i hi
      have eq : address (p + 1) i = address p (i+1) := by
        simp [address, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64]
      rw [eq]
      exact apart (i+1) (by omega)

private theorem keepImage (base p v : Address) (m : Mem)
    (img : HasImage base m)
    (apart : ∀ i, i < 8 → ∀ j, j < 176 → address base j ≠ address p i) :
    HasImage base (m.writeSize .q p v) := by
  intro j hj
  unfold Mem.writeSize
  rw [memoryOther, img j hj]
  intro i hi
  exact apart i hi j hj

/- The following memory round-trip proof is adapted from x86lean X86/Effects.lean
at pinned x86lean commit 2a32a6e; its original author credits vir's
VIRBridge/Mem.lean (Apache-2.0). -/

/-- A store of `n` bytes at `a` leaves every byte outside its span as it was. -/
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

private theorem observePC (i : Instr) (s : Cpu) : (observe i s).pc = s.rip := by
  unfold observe
  split <;> rfl

theorem uniqueReturn {base ret : Address} {s t u : Cpu} {events other : List Access}
    (one : Executes base events s t) (two : Executes base other s u)
    (onePC : t.rip = ret) (twoPC : u.rip = ret)
    (oneEarly : ∀ e ∈ events, e.pc ≠ ret) (twoEarly : ∀ e ∈ other, e.pc ≠ ret) :
    t = u ∧ events = other := by
  induction one generalizing other u with
  | stop =>
    cases two with
    | stop => exact ⟨rfl, rfl⟩
    | next =>
      have never := twoEarly _ List.mem_cons_self
      exact False.elim (never ((observePC _ _).trans onePC))
  | next live loaded path ih =>
    cases two with
    | stop =>
      have never := oneEarly _ List.mem_cons_self
      exact False.elim (never ((observePC _ _).trans twoPC))
    | next live' loaded' trail =>
      have same := Option.some.inj (loaded.symm.trans loaded')
      cases same
      obtain ⟨out, traceEq⟩ := ih trail onePC twoPC
        (fun e he => oneEarly e (List.mem_cons_of_mem _ he))
        (fun e he => twoEarly e (List.mem_cons_of_mem _ he))
      exact ⟨out, congrArg (List.cons _) traceEq⟩


set_option linter.unusedSimpArgs false
theorem traceSafe (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (e : Access) (he : e ∈ trace p) :
    (region p.entry (imageExtent os.profile)).Contains e.pc ∧
      AllowsRead os.profile p e.read ∧ AllowsWrite p e.write ∧
      e.pc ∈ ordinary p.entry := by
  obtain ⟨loc, hloc, rfl⟩ := List.mem_map.mp he
  have approved (r : Route) : ∀ loc ∈ traceSites r, ApprovedSite os.profile offsets r loc := by
    have check : (traceSites r).all (fun i => decide (ApprovedSite os.profile offsets r i)) = true := by
      cases os <;> cases r
      all_goals try (rename_i b; cases b)
      all_goals decide +kernel
    intro i hi
    exact of_decide_eq_true (List.all_eq_true.mp check i hi)
  simpa [ordinary, List.map_map, Function.comp_def] using
    approved_observation p g loc (approved _ loc hloc)

def index (loc : Nat × Location) : Nat :=
  match loc.1 with
  | 0 => 0
  | 3 => 1
  | 6 => 2
  | 9 => 3
  | 13 => 4
  | 19 => 5
  | 23 => 6
  | 26 => 7
  | 32 => 8
  | 35 => 9
  | 38 => 10
  | 41 => 11
  | 43 => 12
  | 46 => 13
  | 48 => 14
  | 53 => 15
  | 59 => 16
  | 66 => 17
  | 68 => 18
  | 75 => 19
  | 77 => 20
  | 84 => 21
  | 86 => 22
  | 90 => 23
  | 92 => 24
  | 97 => 25
  | 100 => 26
  | 102 => 27
  | 106 => 28
  | 110 => 29
  | 113 => 30
  | 119 => 31
  | 121 => 32
  | 125 => 33
  | 127 => 34
  | 132 => 35
  | 139 => 36
  | 141 => 37
  | 147 => 38
  | 151 => 39
  | 154 => 40
  | 156 => 41
  | 159 => 42
  | 163 => 43
  | 167 => 44
  | 169 => 45
  | 170 => 46
  | 175 => 47
  | _ => encodings.length

def Plan (base : Address) (p : Public) : List (Nat × Location) → Cpu → Cpu → Prop
  | [], s, t => s = t
  | loc :: rest, s, t =>
    let i := index loc
    s.rip = address base loc.1 ∧ s.ms = none ∧
    canonical (s.mem.readSize .q s.regs.rsp) = true ∧
    (encodings[i]?.map fun row => observe row.2 s) = some (observedAt p loc) ∧
    (41 ≤ i ∧ i ≤ 43 → s.regs.rdx = p.output) ∧
    Plan base p rest (scalar base s i) t

def SitesValid (rows : List (Nat × Location)) : Prop :=
  ∀ loc ∈ rows, loc.1 ∈ offsets

theorem routeSitesValid (r : Route) : SitesValid (traceSites r) := by
  have check : (traceSites r).all (fun loc => decide (loc.1 ∈ offsets)) = true := by
    cases r
    all_goals try (rename_i b; cases b)
    all_goals decide +kernel
  exact fun row h => of_decide_eq_true (List.all_eq_true.mp check row h)

private theorem memEffect (base : Address) (s : Cpu) (i : Nat) (hi : i < 48) :
    (scalar base s i).mem =
      if i = 41 then (store s 0 .r8).mem
      else if i = 42 then (store s 8 .r10).mem
      else if i = 43 then (store s 16 .r11).mem
      else s.mem := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (simp [scalar, atPC, write, cmp, logical, Cpu.undefBit, branch, shiftLength, returned, store]; try split <;> rfl)

private theorem scalarFrame (base : Address) (s : Cpu) (i : Nat) (hi : i < 48) :
    Frame s (scalar base s i) := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [scalar, atPC, write, cmp, logical, Cpu.undefBit, branch,
    shiftLength, returned, store]
  all_goals
    refine ⟨?_, ?_, rfl, rfl⟩
    · intro r h0 h1 h2 h3 h4 h5 h6 h7
      cases r <;> first | rfl | contradiction
    · rfl

theorem wordOther (m : Mem) (a b v : Address)
    (apart : ∀ j < 8, ∀ i < 8, address a j ≠ address b i) :
    (m.writeSize .q b v).readSize .q a = m.readSize .q a := by
  apply Mem.readN_congr
  intro j hj
  apply memoryOther
  intro i hi
  exact apart j hj i hi

private theorem countBound (loc : Nat × Location) (h : loc.1 ∈ offsets) :
    index loc < encodings.length := by
  obtain ⟨n, k⟩ := loc
  change index (n, .none) < encodings.length
  simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem offsetBack (loc : Nat × Location) (h : loc.1 ∈ offsets) :
    offset ⟨index loc, countBound loc h⟩ = loc.1 := by
  obtain ⟨n, k⟩ := loc
  simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem planExec (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (rows : List (Nat × Location)) (s t : Cpu) (valid : SitesValid rows) (plan : Plan p.entry p rows s t)
    (code : ∀ n ∈ offsets, canonical (address p.entry n) = true)
    (initial : HasImage p.entry s.mem) :
    Executes p.entry (rows.map (observedAt p)) s t ∧ Frame s t := by
  induction rows generalizing s with
  | nil =>
    have eq : s = t := plan
    subst t
    exact ⟨.stop _, fun _ _ _ _ _ _ _ _ _ => rfl, rfl, rfl, rfl⟩
  | cons row tail ih =>
    obtain ⟨pc, live, ret, seen, out, rest⟩ := plan
    have member := valid row List.mem_cons_self
    let i : Fin encodings.length := ⟨index row, countBound row member⟩
    have offsetEq : offset i = row.1 := offsetBack row member
    have obs : observe (inst i) s = observedAt p row := by
      simpa [i, inst, List.getElem?_eq_getElem (countBound row member)] using seen
    have frame := scalarFrame p.entry s (index row) (countBound row member)
    have imageSize : imageExtent os.profile = 176 := by cases os <;> rfl
    have different (which : 41 ≤ index row ∧ index row ≤ 43) (k : Nat) (hk : k + 8 ≤ 24) :
        ∀ a, a < 8 → ∀ b, b < 176 →
          address p.entry b ≠ address (address s.regs.rdx k) a := by
      intro a ha b hb eq
      rw [out which, show address (address p.output k) a = address p.output (k+a) by
        simp [address, BitVec.ofNat_add, BitVec.add_assoc]] at eq
      have left := address_inside p.output 24 (k+a) g.outputValid (by omega)
      have right := address_inside p.entry (imageExtent os.profile) b g.codeValid
        (by rw [imageSize]; exact hb)
      exact g.separatedImage _ left (by rwa [← eq])
    have nextImage : HasImage p.entry (scalar p.entry s (index row)).mem := by
      rw [memEffect p.entry s (index row) (countBound row member)]
      split
      · exact keepImage _ _ _ _ initial (different (by omega) 0 (by decide))
      · split
        · exact keepImage _ _ _ _ initial (different (by omega) 8 (by decide))
        · split
          · exact keepImage _ _ _ _ initial (different (by omega) 16 (by decide))
          · exact initial
    have more := ih (scalar p.entry s (index row)) (fun r hr => valid r (List.mem_cons_of_mem _ hr))
      rest nextImage
    refine ⟨?_, frameTrans frame more.2⟩
    rw [List.map_cons, ← obs]
    apply Executes.next live (fetchImage _ _ i initial (pc.trans (congrArg (address p.entry) offsetEq.symm)))
    rw [scalar_step _ _ i (pc.trans (congrArg (address p.entry) offsetEq.symm)) live code ret]
    exact more.1

end Quic.DerTake.X86_64
