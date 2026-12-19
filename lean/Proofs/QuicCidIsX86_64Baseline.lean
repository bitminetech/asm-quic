import Expected.QuicCidIsX86_64Baseline
import Proofs.QuicCidIsX86_64Call
import Proofs.QuicCidIsBaseline

namespace Quic.CidIs.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract hiding Event
open Quic.Equal (address)
open Quic.Equal.Registered (InsideAccess region within permitsBase)
set_option maxHeartbeats 3000000

private def nativeStep (base callee : Address) (s : Cpu) : Option (Event × Cpu) :=
  if s.ms = none then
    match fetch base s with
    | some i => some (observation i s, step i s)
    | none => (Equal.X86_64.fetch callee s).map fun i => (Equal.X86_64.observation i s, step i s)
  else none

private theorem stepPC (base callee : Address) (s : Cpu) (e : Event) (t : Cpu)
    (h : nativeStep base callee s = some (e,t)) : e.pc = s.rip := by
  unfold nativeStep at h
  split at h
  · split at h
    next i _ =>
      cases Option.some.inj h
      unfold observation
      split
      · rfl
      · unfold Equal.X86_64.observation
        split <;> rfl
    next _ =>
      generalize Equal.X86_64.fetch callee s = fetched at h
      cases fetched with
      | none => simp at h
      | some i =>
        cases Option.some.inj h
        unfold Equal.X86_64.observation
        split <;> rfl
  · contradiction

private theorem ownOffset {base s i} (h : fetch base s = some i) : (s.rip - base).toNat < 35 := by
  unfold fetch at h
  generalize eq : rows.find? (fun row => row.1 == (s.rip - base).toNat) = answer at h
  cases answer with
  | none => simp at h
  | some row =>
    have member := List.mem_of_find?_eq_some eq
    have idx := List.find?_some eq
    have fits : row.1 < 35 := by
      simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (beq_iff_eq.mp idx) ▸ fits

private theorem calleeOffset {base s i} (h : Equal.X86_64.fetch base s = some i) :
    (s.rip - base).toNat < 68 := by
  by_cases small : (s.rip - base).toNat < 68
  · exact small
  exfalso
  have width : Equal.X86_64.widthAt (s.rip - base).toNat = 0 := by
    unfold Equal.X86_64.widthAt
    split <;> omega
  simp only [Equal.X86_64.fetch, width, List.range_zero, List.map_nil] at h
  have empty : Equal.X86_64.decode [] = none := by decide +kernel
  rw [empty] at h
  contradiction

private theorem contains {r : Region} {a : Address} (valid : r.Valid)
    (off : (a - r.base).toNat < r.size) : r.Contains a := by
  have addr : a = address r.base (a - r.base).toNat := by
    unfold address
    rw [BitVec.ofNat_toNat]
    bv_omega
  have inside := within r.base r.size _ 1 valid off (by omega)
  rw [← addr] at inside
  change r.base.toNat ≤ a.toNat ∧ a.toNat + 1 ≤ r.base.toNat + r.size at inside
  exact ⟨inside.1, by omega⟩

private theorem ownChain {base callee s t trace} (h : Executes base trace s t) :
    Registered.Chain (nativeStep base callee) s trace t := by
  induction h with
  | stop => exact .stop _
  | next live fetched _ ih =>
    apply Quic.BytesIs.Registered.Chain.next _ ih
    simp [nativeStep, live, fetched]

private theorem calleeChain {os : OS} {k : Registered.Public} {loans s t trace}
    (lease : Registered.Leases os.profile k loans) (h : Equal.X86_64.Executes k.callee trace s t) :
    Registered.Chain (nativeStep k.entry k.callee) s trace t := by
  have sizeOwn : Registered.textSize os.profile = 35 := by cases os <;> rfl
  have sizeTail : Equal.Registered.activeBytes os.profile = 68 := by cases os <;> rfl
  induction h with
  | stop => exact .stop _
  | @next _ source _ ins live fetched _ ih =>
    have elsewhere : fetch k.entry source = none := by
      cases own : fetch k.entry source with
      | none => rfl
      | some op =>
        have inOwn : (Registered.ownCode os.profile k).Contains source.rip := by
          apply contains (lease.valid (Registered.ownCode os.profile k) (by simp [Registered.borrowed]))
          simpa [Registered.ownCode, region, sizeOwn] using ownOffset own
        have inTail : (Registered.calleeCode os.profile k).Contains source.rip := by
          apply contains (lease.valid (Registered.calleeCode os.profile k) (by simp [Registered.borrowed]))
          simpa [Registered.calleeCode, Equal.Registered.code, Registered.Public.calleeKey, region, sizeTail]
            using calleeOffset fetched
        exact (lease.separateCode _ inOwn inTail).elim
    apply Quic.BytesIs.Registered.Chain.next _ ih
    simp [nativeStep, live, elsewhere, fetched]

private theorem invocationChain {os : OS} {k : Registered.Public} {loans s t trace}
    (lease : Registered.Leases os.profile k loans) (h : Invocation k.entry k.callee trace s t) :
    Registered.Chain (nativeStep k.entry k.callee) s trace t := by
  cases h with
  | direct run => exact ownChain run
  | tail pre _ post => exact (ownChain pre).append (calleeChain (os := os) lease post)

private abbrev ReadSafe (p : Profile) (k : Registered.Public) (r : Option (Address × Nat)) : Prop :=
  ∀ a w, r = some (a,w) → ∃ r ∈ Registered.inputs p k, InsideAccess r a w

private abbrev WriteSafe (k : Registered.Public) (w : Option (Address × Nat)) : Prop :=
  ∀ a n, w = some (a,n) → InsideAccess (Registered.output k) a n

private theorem readN (p : Profile) (k : Registered.Public) : ReadSafe p k (some (k.n, 8)) := by
  intro a w eq
  cases eq
  exact ⟨_, by simp [Registered.inputs], permitsBase _ _⟩

private theorem readM (p : Profile) (k : Registered.Public) : ReadSafe p k (some (k.m, 8)) := by
  intro a w eq
  cases eq
  refine ⟨region k.m 32, by simp [Registered.inputs], ?_⟩
  exact ⟨by simp [region], by simp [region]⟩

private theorem writeOutput (k : Registered.Public) : WriteSafe k (some (k.output, 8)) := by
  intro a w eq
  cases eq
  exact permitsBase _ _

private theorem readStack (os : OS) (k : Registered.Public) : ReadSafe os.profile k (some (k.stack, 8)) := by
  intro a w eq
  cases eq
  have size : os.profile.stack = 8 := by cases os <;> rfl
  refine ⟨region k.stack os.profile.stack, by simp [Registered.inputs], ?_⟩
  rw [size]
  exact permitsBase _ _

private theorem noRead (p : Profile) (k : Registered.Public) : ReadSafe p k none := by
  intro _ _ eq
  cases eq

private theorem noWrite (k : Registered.Public) : WriteSafe k none := by
  intro _ _ eq
  cases eq

private theorem safeOwn (os : OS) (k : Registered.Public) {external}
    (lease : Registered.Leases os.profile k external) (i w : Nat) (pos : 0 < w)
    (fits : i + w ≤ 35) (r d : Option (Address × Nat))
    (read : ReadSafe os.profile k r) (write : WriteSafe k d) :
    Registered.SafeEvent os.profile k (event k.entry i w r d) := by
  have size : Registered.textSize os.profile = 35 := by cases os <;> rfl
  have valid := lease.valid (Registered.ownCode os.profile k) (by simp [Registered.borrowed])
  change (region k.entry (Registered.textSize os.profile)).Valid at valid
  rw [size] at valid
  refine ⟨pos, Or.inl ?_, read, write⟩
  change InsideAccess (region k.entry (Registered.textSize os.profile)) (address k.entry i) w
  rw [size]
  exact within _ _ _ _ valid (by omega) fits

private theorem safeTail (os : OS) (k : Registered.Public) {external}
    (lease : Registered.Leases os.profile k external) (i : Nat) (pos : 0 < Equal.X86_64.widthAt i)
    (fits : i + Equal.X86_64.widthAt i ≤ 68) (r d : Option (Address × Nat))
    (read : ReadSafe os.profile k r) (write : WriteSafe k d) :
    Registered.SafeEvent os.profile k (Equal.X86_64.atOffset k.callee i r d) := by
  have size : Quic.Equal.Registered.activeBytes os.profile = 68 := by cases os <;> rfl
  have valid := lease.valid (Registered.calleeCode os.profile k) (by simp [Registered.borrowed])
  change (region k.callee (Quic.Equal.Registered.activeBytes os.profile)).Valid at valid
  rw [size] at valid
  refine ⟨pos, Or.inr ?_, read, write⟩
  change InsideAccess (region k.callee (Quic.Equal.Registered.activeBytes os.profile)) (address k.callee i) (Equal.X86_64.widthAt i)
  rw [size]
  exact within _ _ _ _ valid (by omega) fits

private theorem addresses (base : Address) (i : Nat) :
    address (address base i) 1 = address base (i + 1) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem safeLoop (os : OS) (k : Registered.Public) {external}
    (lease : Registered.Leases os.profile k external) (start n : Nat)
    (first : start + n ≤ k.readCount) (second : start + n ≤ k.readCount) :
    ∀ e ∈ Equal.X86_64.loopTrace k.callee (address k.p start) (address k.q start) k.output k.stack n,
      Registered.SafeEvent os.profile k e := by
  induction n generalizing start with
  | zero =>
    intro e mem
    simp only [Equal.X86_64.loopTrace, Equal.X86_64.conclusion, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact safeTail os k lease _ (by decide) (by decide) _ _ (noRead os.profile k) (writeOutput k)
            | exact safeTail os k lease _ (by decide) (by decide) _ _ (noRead os.profile k) (noWrite k)
            | exact safeTail os k lease _ (by decide) (by decide) _ _ (readStack os k) (noWrite k)
  | succ n ih =>
    intro e mem
    rw [Equal.X86_64.loopTrace, List.mem_append] at mem
    rcases mem with head | tail
    · have readFirst : ReadSafe os.profile k (some (address k.p start, 1)) := by
        intro a w eq
        cases eq
        have held : region k.p k.readCount ∈ Registered.inputs os.profile k := by simp [Registered.inputs]
        refine ⟨_, held, within _ _ _ _ ?_ (by omega) (by omega)⟩
        exact lease.valid _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ held))
      have readSecond : ReadSafe os.profile k (some (address k.q start, 1)) := by
        intro a w eq
        cases eq
        have held : region k.q k.readCount ∈ Registered.inputs os.profile k := by simp [Registered.inputs]
        refine ⟨_, held, within _ _ _ _ ?_ (by omega) (by omega)⟩
        exact lease.valid _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ held))
      simp only [Equal.X86_64.iteration, List.mem_cons, List.not_mem_nil, or_false] at head
      rcases head with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact safeTail os k lease _ (by decide) (by decide) _ _ readFirst (noWrite k)
              | exact safeTail os k lease _ (by decide) (by decide) _ _ readSecond (noWrite k)
              | exact safeTail os k lease _ (by decide) (by decide) _ _ (noRead os.profile k) (noWrite k)
    · rw [addresses, addresses] at tail
      exact ih (start + 1) (by omega) (by omega) e tail


private theorem safeTrace (os : OS) (load : Load os.profile) (s : Cpu)
    (h : BaselineEntry os load s) (e : Event) (present : e ∈ publicTrace load.actualEntry (destination load) s) :
    Registered.SafeEvent os.profile (key (os := os) load s) e := by
  obtain ⟨external, lease⟩ := h.loans
  let k := key (os := os) load s
  change Registered.SafeEvent os.profile k e
  unfold publicTrace at present
  rcases List.mem_append.mp present with before | rest
  · rcases List.mem_append.mp before with head | bound
    · simp only [prefixTrace, List.mem_cons, List.not_mem_nil, or_false] at head
      rcases head with rfl | rfl | rfl
      · exact safeOwn os k lease _ _ (by decide) (by decide) _ _ (readN os.profile k) (noWrite k)
      · exact safeOwn os k lease _ _ (by decide) (by decide) _ _ (readM os.profile k) (noWrite k)
      · exact safeOwn os k lease _ _ (by decide) (by decide) _ _ (noRead os.profile k) (noWrite k)
    · by_cases same : count s = extent s
      · simp only [boundTrace, if_pos same, List.mem_cons, List.not_mem_nil, or_false] at bound
        rcases bound with rfl | rfl <;>
          exact safeOwn os k lease _ _ (by decide) (by decide) _ _ (noRead os.profile k) (noWrite k)
      · simp [boundTrace, same] at bound
  · by_cases compare : compares s
    · rw [if_pos compare] at rest
      rcases List.mem_append.mp rest with args | called
      · simp only [takeTailTrace, List.mem_cons, List.not_mem_nil, or_false] at args
        rcases args with rfl | rfl | rfl | rfl <;>
          exact safeOwn os k lease _ _ (by decide) (by decide) _ _ (noRead os.profile k) (noWrite k)
      · simp only [List.cons_append, List.nil_append, List.mem_cons] at called
        rcases called with rfl | rfl | loop
        · exact safeTail os k lease 0 (by decide) (by decide) _ _ (readN os.profile k) (noWrite k)
        · exact safeTail os k lease 3 (by decide) (by decide) _ _ (noRead os.profile k) (noWrite k)
        · have allowed : k.compares := ⟨congrArg BitVec.toNat compare.1, compare.2⟩
          have seek : e ∈ Equal.X86_64.loopTrace k.callee (address k.p 0) (address k.q 0) k.output k.stack k.count := by
            simpa [address, k, key] using loop
          have accessible : 0 + k.count ≤ k.readCount := by simp [Registered.Public.readCount, allowed]
          exact safeLoop os k lease 0 k.count accessible accessible e seek
    · rw [if_neg compare] at rest
      simp only [returnTrace, List.mem_cons, List.not_mem_nil, or_false] at rest
      rcases rest with rfl | rfl | rfl
      · exact safeOwn os k lease _ _ (by decide) (by decide) _ _ (noRead os.profile k) (noWrite k)
      · exact safeOwn os k lease _ _ (by decide) (by decide) _ _ (noRead os.profile k) (writeOutput k)
      · exact safeOwn os k lease _ _ (by decide) (by decide) _ _ (readStack os k) (noWrite k)

private theorem facts (os : OS) (load : Load os.profile) (s : Cpu) (h : BaselineEntry os load s) :
    ∃ t, observes (os := os) load s (publicTrace load.actualEntry (destination load) s) t ∧
      t.ms = none ∧ t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp + 8 ∧ visibleMemory s t ∧ ambient t = ambient s ∧
      (publicTrace load.actualEntry (destination load) s).length ≤ 10 * (count s).toNat + 21 ∧
      transfer (os := os) load s (publicTrace load.actualEntry (destination load) s) t := by
  obtain ⟨t, run, pc, live, status, stack, mem, frame, length, calls⟩ := checkedTransfer os load s h.toAdmitted
  refine ⟨t, ⟨run, pc, ?_⟩, live, status, stack, mem, frame, length, calls⟩
  obtain ⟨_, lease⟩ := h.loans
  intro e present
  exact (safeTrace os load s h e present).noResume lease

private theorem observedFacts (os : OS) (load : Load os.profile) (s t : Cpu)
    (trace : List Event) (h : BaselineEntry os load s) (observed : observes (os := os) load s trace t) :
    trace = publicTrace load.actualEntry (destination load) s ∧
      t.rip = load.actualCall + 5 ∧ t.ms = none ∧ t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      visibleMemory s t ∧ ambient t = ambient s ∧ trace.length ≤ 10 * (count s).toNat + 21 ∧
      transfer (os := os) load s trace t := by
  obtain ⟨u, ⟨first, pc, apart⟩, live, status, stack, mem, frame, length, calls⟩ := facts os load s h
  obtain ⟨second, rpc, apart'⟩ := observed
  obtain ⟨_, lease⟩ := h.loans
  obtain ⟨rfl, rfl⟩ := Quic.BytesIs.Registered.Chain.completedUnique Cpu.rip (stepPC load.actualEntry (destination load))
    (invocationChain (os := os) lease second) (invocationChain (os := os) lease first) rpc pc apart' apart
  exact ⟨rfl, rpc, live, status, stack, mem, frame, length, calls⟩

private theorem pairedTrace {os : OS} {load load' : Load os.profile} {s s' : Cpu}
    (h : key (os := os) load s = key (os := os) load' s') :
    publicTrace load.actualEntry (destination load) s =
      publicTrace load'.actualEntry (destination load') s' := by
  have entry := congrArg Registered.Public.entry h
  have tail := congrArg Registered.Public.callee h
  have p := congrArg Registered.Public.p h
  have n := congrArg Registered.Public.n h
  have q := congrArg Registered.Public.q h
  have m := congrArg Registered.Public.m h
  have out := congrArg Registered.Public.output h
  have stack := congrArg Registered.Public.stack h
  have countEq := congrArg Registered.Public.count h
  have extentEq := congrArg Registered.Public.extent h
  change (count s).toNat = (count s').toNat at countEq
  change (extent s).toNat = (extent s').toNat at extentEq
  have cn := BitVec.eq_of_toNat_eq countEq
  have en := BitVec.eq_of_toNat_eq extentEq
  simp only [key] at entry tail p n q m out stack
  simp only [publicTrace, prefixTrace, boundTrace, compares, takeTailTrace, returnTrace,
    entry, tail, p, q, n, m, out, stack, cn, en]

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
private theorem roundtrip_readSize_writeSize_q (m : Mem) (a v : BitVec 64) : (m.writeSize .q a v).readSize .q a = v := by
  show (m.writeN a v 8).readN a 8 = v
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [roundtrip_readN_bytes _ 8 a v (fun k hk => roundtrip_writeN_in m 8 a v k hk (Nat.le_refl _)) i]
  simp [show i < 8 * 8 by omega]

private theorem fetchBound (base callee : Address) (s : Cpu) :
    ∀ e ∈ publicTrace base callee s, e.fetch ≤ 15 := by
  have loopWidths : ∀ a b n, ∀ e ∈ Equal.X86_64.loopTrace callee a b s.regs.rcx s.regs.rsp n, e.fetch ≤ 15 := by
    intro a b n
    induction n generalizing a b with
    | zero =>
      intro e h
      simp only [Equal.X86_64.loopTrace, Equal.X86_64.conclusion, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Equal.X86_64.atOffset, Equal.X86_64.widthAt]
    | succ n ih =>
      intro e h
      rw [Equal.X86_64.loopTrace, List.mem_append] at h
      rcases h with h | h
      · simp only [Equal.X86_64.iteration, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Equal.X86_64.atOffset, Equal.X86_64.widthAt]
      · exact ih _ _ e h
  intro e h
  unfold publicTrace at h
  rcases List.mem_append.mp h with before | body
  · rcases List.mem_append.mp before with head | bound
    · simp only [prefixTrace, List.mem_cons, List.not_mem_nil, or_false] at head
      rcases head with rfl | rfl | rfl <;> simp [event]
    · unfold boundTrace at bound
      split at bound
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at bound
        rcases bound with rfl | rfl <;> simp [event]
      · simp at bound
  · split at body
    · rcases List.mem_append.mp body with args | tail
      · simp only [takeTailTrace, List.mem_cons, List.not_mem_nil, or_false] at args
        rcases args with rfl | rfl | rfl | rfl <;> simp [event]
      · simp only [List.cons_append, List.nil_append, List.mem_cons] at tail
        rcases tail with rfl | rfl | tail
        · simp [Equal.X86_64.atOffset, Equal.X86_64.widthAt]
        · simp [Equal.X86_64.atOffset, Equal.X86_64.widthAt]
        · exact loopWidths _ _ _ _ tail
    · simp only [returnTrace, List.mem_cons, List.not_mem_nil, or_false] at body
      rcases body with rfl | rfl | rfl <;> simp [event]

private theorem baseline (os : OS) : Equal (Registered.requirements (registered os)) := by
  apply Registered.completed
  · intro l s trace t h run
    exact (observedFacts os l s t trace h run).2.2.2.1
  · intro l s trace t h run
    have mem := (observedFacts os l s t trace h run).2.2.2.2.2.1
    change t.mem.readSize .q s.regs.rcx = _
    rw [visibleMemory] at mem
    rw [mem]
    exact roundtrip_readSize_writeSize_q _ _ _
  · intro l s trace t h run e present
    change e ∈ trace at present
    rw [(observedFacts os l s t trace h run).1] at present
    exact safeTrace os l s h e present
  · intro l s h
    exact h.loans
  · intro l s trace t h run
    obtain ⟨_, ret, live, _, stack, mem, frame, _, _⟩ := observedFacts os l s t trace h run
    constructor
    · intro a apart
      change t.mem.read a = _
      rw [visibleMemory] at mem
      rw [mem]
      apply roundtrip_writeN_frame
      intro j inside eq
      exact apart j inside eq.symm
    · exact ⟨ret, live, stack, frame⟩
  · constructor
    · intro l s h
      obtain ⟨t, run, _⟩ := facts os l s h
      exact ⟨_, t, run⟩
    · intro l s trace t h run
      exact (observedFacts os l s t trace h run).2.2.2.2.2.2.2.1
  · intro l s trace t l' s' trace' t' h h' run run' same
    exact (observedFacts os l s t trace h run).1.trans
      ((pairedTrace same).trans (observedFacts os l' s' t' trace' h' run').1.symm)
  · intro l s trace t h run
    exact (observedFacts os l s t trace h run).2.2.2.2.2.1
  · intro l s trace t h run
    change List.filterMap _ trace = []
    rw [(observedFacts os l s t trace h run).1]
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    exact if_pos ⟨(safeTrace os l s h e he).1, fetchBound _ _ _ e he⟩
  · intro l s trace t h run
    exact (observedFacts os l s t trace h run).2.2.2.2.2.2.2.2
  · exact fun _ _ => rfl

theorem linux_equal : LinuxEqual := baseline .linux
theorem windows_equal : WindowsEqual := baseline .windows
theorem macos_equal : MacosEqual := baseline .macos

/-- A nested caller can use the registered trace and the precise memory
    update without choosing any particular final machine state. -/
theorem callerFacts (os : OS) (load : Load os.profile) (s : Cpu) (h : BaselineEntry os load s) :
    ∃ t, observes (os := os) load s (publicTrace load.actualEntry (destination load) s) t ∧
      t.ms = none ∧ t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp + 8 ∧ visibleMemory s t ∧ ambient t = ambient s ∧
      (publicTrace load.actualEntry (destination load) s).length ≤ 10 * (count s).toNat + 21 ∧
      transfer (os := os) load s (publicTrace load.actualEntry (destination load) s) t := facts os load s h

theorem callerTrace {os : OS} {load load' : Load os.profile} {s s' : Cpu}
    (h : key (os := os) load s = key (os := os) load' s') :
    publicTrace load.actualEntry (destination load) s =
      publicTrace load'.actualEntry (destination load') s' := pairedTrace h

theorem callerUnique {os : OS} {load : Load os.profile} {s t u : Cpu}
    {xs ys : List Equal.Registered.Event} (entry : BaselineEntry os load s)
    (first : observes (os := os) load s xs t)
    (second : observes (os := os) load s ys u) : t = u := by
  obtain ⟨_, lease⟩ := entry.loans
  exact (Quic.BytesIs.Registered.Chain.completedUnique Cpu.rip (stepPC load.actualEntry (destination load))
    (invocationChain (os := os) lease first.1) (invocationChain (os := os) lease second.1)
    first.2.1 second.2.1 first.2.2 second.2.2).2

end Quic.CidIs.X86_64
