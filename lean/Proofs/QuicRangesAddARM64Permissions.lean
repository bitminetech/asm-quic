import Proofs.QuicRangesAddARM64Run

namespace Quic.RangesAdd.ARM64

open Arm64 Quic.Baseline Quic.RangesAdd.Registered
open Quic.Put24.Contract (Event Load)
open Quic.CrxTouches.Registered (Fits Obs Chain)

/-- Restrict data permission without changing byte values or executable permission. -/
def restrictData (read write : Word → Bool) (mem : Memory) : Memory :=
  ⟨fun a => (mem.cells a).map fun (p, b) =>
    (p.map (fun grant => { grant with r := grant.r && read a, w := grant.w && write a }), b)⟩

private theorem restricted_byte (read write : Word → Bool) (mem : Memory) (a : Word) :
    (restrictData read write mem).read8 a = mem.read8 a := by
  rcases h : mem.cells a with _ | ⟨p, b⟩ <;> simp [restrictData, Memory.read8, h]

private theorem restricted_bytes (read write : Word → Bool) (mem : Memory) :
    memoryBytes (restrictData read write mem) = memoryBytes mem := by
  funext i
  simp [memoryBytes, restricted_byte]

private theorem restricted_raw (read write : Word → Bool) (mem : Memory) (a : Word) :
    (restrictData read write mem).rawPerm a =
      (mem.rawPerm a).map (fun grant => { grant with r := grant.r && read a, w := grant.w && write a }) := by
  rcases h : mem.cells a with _ | ⟨p, b⟩ <;> simp [restrictData, Memory.rawPerm, h]

private theorem restricted_perm (read write : Word → Bool) (mem : Memory) (a : Word) :
    (restrictData read write mem).perm a =
      (mem.perm a).map (fun grant => { grant with r := grant.r && read a, w := grant.w && write a }) := by
  rcases h : mem.cells a with _ | ⟨p, b⟩
  · simp [restrictData, Memory.perm, h]
  · cases p <;> simp [restrictData, Memory.perm, h, Perm.rwx]

private theorem restricted_lazy (read write : Word → Bool) (mem : Memory) (a : Word) :
    (restrictData read write mem).isLazyFree a = mem.isLazyFree a := by
  rcases h : mem.cells a with _ | ⟨p, b⟩
  · simp [restrictData, Memory.isLazyFree, h]
  · cases p <;> simp [restrictData, Memory.isLazyFree, h]

private theorem exec_unchanged (read write : Word → Bool) (mem : Memory) (a : Word) (n : Nat) :
    (restrictData read write mem).canExec a n = mem.canExec a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change (((restrictData read write mem).perm a).x &&
        (restrictData read write mem).canExec (a + 1) n) =
      ((mem.perm a).x && mem.canExec (a + 1) n)
    rw [ih, restricted_perm]
    cases mem.perm a <;> rfl

private theorem no_lazy_unchanged (read write : Word → Bool) (mem : Memory) (a : Word) (n : Nat) :
    (restrictData read write mem).allNoLazyFree a n = mem.allNoLazyFree a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change (!(restrictData read write mem).isLazyFree a &&
        (restrictData read write mem).allNoLazyFree (a + 1) n) =
      (!mem.isLazyFree a && mem.allNoLazyFree (a + 1) n)
    rw [ih, restricted_lazy]

def permits (mask : Word → Bool) (a : Word) (n : Nat) : Bool :=
  match n with
  | 0 => true
  | Nat.succ n => mask a && permits mask (a + 1) n

theorem permits_iff (mask : Word → Bool) (a : Word) (n : Nat) :
    permits mask a n = true ↔ ∀ i < n, mask (a + BitVec.ofNat 64 i) = true := by
  induction n generalizing a with
  | zero => simp [permits]
  | succ n ih =>
    simp only [permits, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨head, tail⟩ i hi
      cases i with
      | zero => simpa using head
      | succ i =>
        have h := tail i (by omega)
        have addr : a + 1 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i+1) := by
          rw [BitVec.ofNat_add]
          bv_omega
        rwa [addr] at h
    · intro h
      refine ⟨by simpa using h 0 (by omega), ?_⟩
      intro i hi
      have step := h (i+1) (by omega)
      simpa only [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 i) 1#64]
        using step

theorem restrict_canRead (read write : Word → Bool) (mem : Memory) (a : Word) (n : Nat) :
    (restrictData read write mem).canRead a n = (mem.canRead a n && permits read a n) := by
  have mask (a : Word) (n : Nat) :
      (restrictData read write mem).allPerm (fun p => p.r) a n =
        (mem.allPerm (fun p => p.r) a n && permits read a n) := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      change (((restrictData read write mem).perm a).r &&
          (restrictData read write mem).allPerm (fun p => p.r) (a + 1) n) =
        (((mem.perm a).r && mem.allPerm (fun p => p.r) (a + 1) n) &&
          (read a && permits read (a + 1) n))
      rw [ih, restricted_perm]
      cases mem.perm a <;>
        simp [Option.map, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]
  unfold Memory.canRead
  rw [mask, no_lazy_unchanged]
  simp only [Bool.and_assoc, Bool.and_comm (permits read a n)]

theorem restrict_canWrite (read write : Word → Bool) (mem : Memory) (a : Word) (n : Nat) :
    (restrictData read write mem).canWrite a n = (mem.canWrite a n && permits write a n) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change ((((restrictData read write mem).perm a).w &&
          !((restrictData read write mem).perm a).x) &&
          (restrictData read write mem).canWrite (a + 1) n) =
        ((((mem.perm a).w && !(mem.perm a).x) && mem.canWrite (a + 1) n) &&
          (write a && permits write (a + 1) n))
    rw [ih, restricted_perm]
    cases mem.perm a <;>
      simp [Option.map, Bool.and_assoc, Bool.and_left_comm]

private theorem restrict_write8 (read write : Word → Bool) (mem : Memory) (a : Word) (value : BitVec 8) :
    restrictData read write (mem.write8 a value) = (restrictData read write mem).write8 a value := by
  apply congrArg Memory.mk
  funext b
  by_cases same : b = a
  · subst b
    have cell (m : Memory) : (m.write8 a value).cells a =
        some ((m.rawPerm a).map (fun p => { p with lazyFree := false }), value) := by
      unfold Memory.write8
      simp only [ite_true]
      cases m.rawPerm a <;> rfl
    change ((mem.write8 a value).cells a).map (fun (p, b) =>
        (p.map (fun grant => { grant with r := grant.r && read a, w := grant.w && write a }), b)) =
      ((restrictData read write mem).write8 a value).cells a
    rw [cell, cell, restricted_raw]
    cases mem.rawPerm a <;> rfl
  · simp [restrictData, Memory.write8, same]

private theorem restrict_writeSized (read write : Word → Bool) (mem : Memory) (width : MemWidth)
    (a value : Word) :
    restrictData read write (mem.writeSized width a value) =
      (restrictData read write mem).writeSized width a value := by
  cases width <;> simp only [Memory.writeSized, Memory.write16, Memory.write32, Memory.write64,
    restrict_write8]

private theorem restrict_readSized (read write : Word → Bool) (mem : Memory) (width : MemWidth)
    (signed : Bool) (a : Word) :
    (restrictData read write mem).readSized width signed a = mem.readSized width signed a := by
  cases width <;> simp only [Memory.readSized, Memory.read16, Memory.read32, Memory.read64,
    restricted_byte]

def restrictState (read write : Word → Bool) (s : State) : State :=
  s.setMem (restrictData read write s.mem)

private theorem mask_fetch (read write : Word → Bool) (base : Word) (s : State) :
    (program base).fetchMem (restrictState read write s).mem s.pc =
      (program base).fetchMem s.mem s.pc := by
  unfold Program.fetchMem
  change (if _ then _ else if _ then _ else if
    !(restrictData read write s.mem).canExec s.pc 4 then _ else
    decode ((restrictData read write s.mem).read32 s.pc)) = _
  rw [exec_unchanged]
  simp only [Memory.read32, restricted_byte]

private def allowedEvent (read write : Word → Bool) (e : Event) : Prop :=
  match e.kind with
  | .read => permits read e.address e.width = true
  | .write => permits write e.address e.width = true
  | .fetch => False

private theorem mask_reg64 (read write : Word → Bool) (s : State) (r : Reg) :
    (restrictState read write s).readReg64 r = s.readReg64 r := by cases r <;> rfl

private theorem mask_readReg (read write : Word → Bool) (s : State) (w : Width) (r : Reg) :
    (restrictState read write s).readReg w r = s.readReg w r := by cases w <;> cases r <;> rfl

private theorem mask_writeReg (read write : Word → Bool) (s : State) (w : Width) (r : Reg) (v : Word) :
    (restrictState read write s).writeReg w r v = restrictState read write (s.writeReg w r v) := by
  cases w <;> cases r <;> rfl

private theorem mask_writeReg64 (read write : Word → Bool) (s : State) (r : Reg) (v : Word) :
    (restrictState read write s).writeReg64 r v = restrictState read write (s.writeReg64 r v) := by
  cases r <;> rfl

private theorem mask_advance (read write : Word → Bool) (s : State) :
    (restrictState read write s).advancePC = restrictState read write s.advancePC := rfl

private theorem mask_pc (read write : Word → Bool) (s : State) (pc : Word) :
    (restrictState read write s).setPC pc = restrictState read write (s.setPC pc) := rfl

private theorem mask_pstate (read write : Word → Bool) (s : State) (ps : PState) :
    (restrictState read write s).setPState ps = restrictState read write (s.setPState ps) := rfl

set_option maxHeartbeats 1500000 in
/-- The permissions mask leaves every successful ordinary instruction's values and observations intact. -/
private theorem mask_eval (read write : Word → Bool) (base : Word) (s : State)
    (inst : Instr) (localInst : ordinary inst = true)
    (success : ((program base).evalInst inst (restrictState read write s)).status = .Running) :
    (program base).evalInst inst (restrictState read write s) =
      restrictState read write ((program base).evalInst inst s) ∧
      (∀ e ∈ (observe inst s).data, allowedEvent read write e) := by
  cases inst <;> simp only [ordinary, Bool.false_eq_true] at localInst
  case ldr w width signed reg dst =>
    let ea := (evalAddrMode s dst).1
    let wb := (evalAddrMode s dst).2
    have addr : evalAddrMode (restrictState read write s) dst = (ea, wb) := by
      cases dst <;> rfl
    have plainAddr : evalAddrMode s dst = (ea, wb) := by
      dsimp [ea, wb]
    have align : checkAddrSPAligned (restrictState read write s) dst = checkAddrSPAligned s dst := by
      cases dst <;> rfl
    simp only [Program.evalInst, execInstWithSvc, execLdr, align, addr, plainAddr,
      show (restrictState read write s).mem = restrictData read write s.mem from rfl] at success ⊢
    by_cases aligned : checkAddrSPAligned s dst = true
    · simp only [aligned, Bool.not_true, Bool.false_eq_true, if_false] at success ⊢
      have readable : (restrictData read write s.mem).canRead ea width.bytes = true := by
        by_cases yes : (restrictData read write s.mem).canRead ea width.bytes = true
        · exact yes
        · have no := Bool.eq_false_iff.mpr yes
          simp [no, State.setStatus] at success
      have grants : s.mem.canRead ea width.bytes = true ∧ permits read ea width.bytes = true := by
        simpa only [Bool.and_eq_true] using
          (restrict_canRead read write s.mem ea width.bytes).symm.trans readable
      simp only [readable, grants.1, Bool.not_true, Bool.false_eq_true, if_false]
      refine ⟨?_, ?_⟩
      · simp only [restrict_readSized]
        cases wb with
        | none => cases w <;> cases reg <;> rfl
        | some pair => rcases pair with ⟨r,v⟩; cases w <;> cases reg <;> cases r <;> rfl
      · intro e seen
        simp only [observe, List.mem_singleton] at seen
        subst e
        exact grants.2
    · have no := Bool.eq_false_iff.mpr aligned
      simp [no, State.setStatus] at success
  case str width reg dst =>
    let ea := (evalAddrMode s dst).1
    let wb := (evalAddrMode s dst).2
    have addr : evalAddrMode (restrictState read write s) dst = (ea, wb) := by
      cases dst <;> rfl
    have plainAddr : evalAddrMode s dst = (ea, wb) := by
      dsimp [ea, wb]
    have align : checkAddrSPAligned (restrictState read write s) dst = checkAddrSPAligned s dst := by
      cases dst <;> rfl
    simp only [Program.evalInst, execInstWithSvc, execStr, align, addr, plainAddr,
      show (restrictState read write s).mem = restrictData read write s.mem from rfl] at success ⊢
    by_cases aligned : checkAddrSPAligned s dst = true
    · simp only [aligned, Bool.not_true, Bool.false_eq_true, if_false] at success ⊢
      have writable : (restrictData read write s.mem).canWrite ea width.bytes = true := by
        by_cases yes : (restrictData read write s.mem).canWrite ea width.bytes = true
        · exact yes
        · have no := Bool.eq_false_iff.mpr yes
          simp [no, State.setStatus] at success
      have grants : s.mem.canWrite ea width.bytes = true ∧ permits write ea width.bytes = true := by
        simpa only [Bool.and_eq_true] using
          (restrict_canWrite read write s.mem ea width.bytes).symm.trans writable
      simp only [writable, grants.1, Bool.not_true, Bool.false_eq_true, if_false]
      refine ⟨?_, ?_⟩
      · have val : (restrictState read write s).readReg64 reg = s.readReg64 reg := by cases reg <;> rfl
        rw [val]
        simp only [← restrict_writeSized]
        cases wb with
        | none => rfl
        | some pair => rcases pair with ⟨r,v⟩; cases r <;> rfl
      · intro e seen
        simp only [observe, List.mem_singleton] at seen
        subst e
        exact grants.2
    · have no := Bool.eq_false_iff.mpr aligned
      simp [no, State.setStatus] at success
  all_goals
    refine ⟨?_, ?_⟩
    · simp only [Program.evalInst, execInstWithSvc, execAddSubImm, execAddSubShift, execBitfield,
        execLogicalShift, execCondSelect, execMoveWide, mask_readReg, mask_reg64,
        show (restrictState read write s).pstate = s.pstate from rfl,
        show (restrictState read write s).pc = s.pc from rfl]
      first
      | rfl
      | simp only [mask_writeReg, mask_advance, mask_pc, mask_pstate]; rfl
      | split <;> simp only [mask_writeReg, mask_advance, mask_pc, mask_pstate] <;> rfl
    · simp [observe]

private theorem observe_mask (read write : Word → Bool) (s : State) (inst : Instr) :
    observe inst (restrictState read write s) = observe inst s := by
  cases inst
  case ldr w width signed reg addr => cases addr <;> rfl
  case str width reg addr => cases addr <;> rfl
  all_goals rfl

private theorem chain_starts_running {base cont : Word} {s t : State} {trace : List Obs}
    (run : Chain (locatedTransition base cont) s trace t) (final : t.status = .Running) :
    s.status = .Running := by
  cases run with
  | nil => exact final
  | next head _ => exact head.1.2.1

private theorem mask_chain (read write : Word → Bool) (base cont : Word)
    {a b : State} {trace : List Obs} (run : Chain (locatedTransition base cont) a trace b)
    (final : b.status = .Running) (s : State) (initial : a = restrictState read write s) :
    ∃ t, Chain (transition base cont) s trace t ∧ b = restrictState read write t ∧
      ∀ o ∈ trace, ∀ e ∈ o.data, allowedEvent read write e := by
  induction run generalizing s with
  | nil => exact ⟨s, .nil _, initial, by simp⟩
  | next head tail ih =>
    obtain ⟨beforeContinuation, running, i, fetched, observed, evaluated⟩ := head.1
    have supported := head.2.2.1 i fetched
    rw [initial] at fetched observed evaluated
    rw [show (restrictState read write s).pc = s.pc from rfl, mask_fetch] at fetched
    rw [observe_mask] at observed
    obtain ⟨commutes, permitsData⟩ := mask_eval read write base s i supported
      (evaluated ▸ chain_starts_running tail final)
    let next := (program base).evalInst i s
    rw [initial] at beforeContinuation running
    have liftedStep : transition base cont s _ next :=
      ⟨beforeContinuation, running, i, fetched, observed, rfl⟩
    obtain ⟨t, steps, finalMask, dataMask⟩ := ih final next (evaluated.trans commutes)
    refine ⟨t, .next liftedStep steps, finalMask, ?_⟩
    intro o seen e event
    rcases List.mem_cons.mp seen with same | later
    · subst o
      exact permitsData e (observed ▸ event)
    · exact dataMask o later e event

private def inRegion (r : Region) (a : Word) : Bool :=
  decide (r.base.toNat ≤ a.toNat ∧ a.toNat < r.base.toNat + r.size)

private theorem inRegion_iff (r : Region) (a : Word) :
    inRegion r a = true ↔ r.Contains a := by
  simp [inRegion, Region.Contains]

private theorem mask_region (r : Region) (valid : r.Valid)
    (mask : Word → Bool) (permitsRegion : ∀ a, r.Contains a → mask a = true)
    {i width : Nat} (fits : i + width ≤ r.size) :
    permits mask (r.base + BitVec.ofNat 64 i) width = true := by
  apply (permits_iff _ _ _).2
  intro j inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact permitsRegion _ (offset_contains r valid (i+j) (by omega))

private theorem mask_region_read (read write : Word → Bool) (mem : Memory)
    (r : Region) (valid : r.Valid) (original : regionAllows mem.canRead r)
    (permitsRegion : ∀ a, r.Contains a → read a = true) :
    regionAllows (restrictData read write mem).canRead r := by
  intro i width fits
  rw [restrict_canRead, original i width fits, mask_region r valid read permitsRegion fits]
  rfl

private theorem mask_region_write (read write : Word → Bool) (mem : Memory)
    (r : Region) (valid : r.Valid) (original : regionAllows mem.canWrite r)
    (permitsRegion : ∀ a, r.Contains a → write a = true) :
    regionAllows (restrictData read write mem).canWrite r := by
  intro i width fits
  rw [restrict_canWrite, original i width fits, mask_region r valid write permitsRegion fits]
  rfl

/-- Admissibility survives masking data permissions to the two read loans and the single write loan. -/
private theorem mask_entered (os : OS) (load : Load os.profile) (s : State)
    (entered : Entered (registered os) load s) :
    let list := listLoan (memoryBytes s.mem) (layout load s)
    let request := requestLoan (layout load s)
    let read := fun a => inRegion list a || inRegion request a
    Entered (registered os) load (restrictState read (inRegion list) s) := by
  dsimp only
  let list := listLoan (memoryBytes s.mem) (layout load s)
  let request := requestLoan (layout load s)
  let read := fun a => inRegion list a || inRegion request a
  let write := inRegion list
  have layoutMask : layout load (restrictState read write s) = layout load s := rfl
  have bytesMask : memoryBytes (restrictState read write s).mem = memoryBytes s.mem :=
    restricted_bytes read write s.mem
  obtain ⟨entry, loans⟩ := entered
  change Admitted os.profile load s at entry
  change Loans os.profile image (memoryBytes s.mem) (layout load s) at loans
  change Admitted os.profile load (restrictState read write s) ∧
    Loans os.profile image (memoryBytes (restrictState read write s).mem)
      (layout load (restrictState read write s))
  refine ⟨?_, by rwa [layoutMask, bytesMask]⟩
  have acceptsList : ∀ a, list.Contains a → read a = true := by
    intro a inside
    exact Bool.or_eq_true_iff.mpr (.inl ((inRegion_iff _ _).2 inside))
  have acceptsRequest : ∀ a, request.Contains a → read a = true := by
    intro a inside
    exact Bool.or_eq_true_iff.mpr (.inr ((inRegion_iff _ _).2 inside))
  refine ⟨by rw [layoutMask, bytesMask]; exact entry.linked, entry.pc, entry.live, ?_, ?_, ?_, ?_,
    entry.continuation, by rw [layoutMask]; exact entry.continuationAligned⟩
  · intro i
    obtain ⟨aligned, exec, bytes⟩ := entry.image i
    refine ⟨aligned, ?_, ?_⟩
    · exact (exec_unchanged _ _ _ _ _).trans exec
    · change (restrictData read write s.mem).read32 _ = _
      simp only [Memory.read32, restricted_byte] at bytes ⊢
      exact bytes
  · rw [layoutMask, bytesMask]
    exact mask_region_read _ _ _ list loans.list entry.listRead acceptsList
  · rw [layoutMask, bytesMask]
    exact mask_region_write _ _ _ list loans.list entry.listWrite (fun a => (inRegion_iff _ a).2)
  · rw [layoutMask]
    exact mask_region_read _ _ _ request loans.request entry.params acceptsRequest

/-- Every accessed byte lies in the borrowed read or write region on every admitted prefix. -/
theorem registered_data_bytes (os : OS) :
    AllRuns (registered os) fun load s trace _ =>
      let list := listLoan (memoryBytes s.mem) (layout load s)
      let request := requestLoan (layout load s)
      ∀ o ∈ trace, ∀ e ∈ o.data, ∀ i < e.width,
        let byte := e.address + BitVec.ofNat 64 i
        match e.kind with
        | .read => list.Contains byte ∨ request.Contains byte
        | .write => list.Contains byte
        | .fetch => False := by
  intro load s trace u entered candidate list request o eventIn e event i offset
  let read := fun a => inRegion list a || inRegion request a
  let write := inRegion list
  obtain ⟨masked, canonical, run, _, complete, abi, _, _⟩ :=
    registered_execution os load (restrictState read write s) (mask_entered os load s entered)
  obtain ⟨t, lifted, maskFinal, observed⟩ := mask_chain read write _ _ run abi.2.2.1 s rfl
  have done : (registered os).complete load s t := by
    rw [maskFinal] at complete
    exact complete
  obtain ⟨tail, eq, _⟩ := prefix_of_complete
    (step := (registered os).step load s) (done := (registered os).complete load s)
    transition_deterministic (registered_terminal os load s) lifted done candidate
  have onCanonical : o ∈ canonical := by rw [eq]; exact List.mem_append_left tail eventIn
  have permitted := observed o onCanonical e event
  cases k : e.kind with
  | read =>
    simp only [allowedEvent, k] at permitted
    exact (Bool.or_eq_true_iff.mp ((permits_iff _ _ _).1 permitted i offset)).imp
      (fun h => (inRegion_iff _ _).1 h) (fun h => (inRegion_iff _ _).1 h)
  | write =>
    simp only [allowedEvent, k] at permitted
    exact (inRegion_iff _ _).1 ((permits_iff _ _ _).1 permitted i offset)
  | fetch => simp [allowedEvent, k] at permitted

def PublicReadByte (m : ByteMemory) (l : Layout) (a : Word) : Prop :=
  a = l.list ∨
    (l.list.toNat + 8 ≤ a.toNat ∧ a.toNat < l.list.toNat + publicReadLimit m l) ∨
    (requestLoan l).Contains a

private def publicMask (m : ByteMemory) (l : Layout) (a : Word) : Bool :=
  decide (a = l.list ∨
    (l.list.toNat + 8 ≤ a.toNat ∧ a.toNat < l.list.toNat + publicReadLimit m l)) ||
    inRegion (requestLoan l) a

private theorem publicMask_iff (m : ByteMemory) (l : Layout) (a : Word) :
    publicMask m l a = true ↔ PublicReadByte m l a := by
  rw [publicMask, Bool.or_eq_true_iff, decide_eq_true_eq, inRegion_iff]
  exact or_assoc

attribute [local irreducible] listBytes publicReadLimit

private theorem public_mask_rows (m : ByteMemory) (l : Layout)
    (listValid : (listLoan m l).Valid) :
    rowAllows (permits (publicMask m l)) l.list (publicReadLimit m l) := by
  intro i width low high
  apply (permits_iff _ _ _).2
  intro j inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have capacity := publicReadLimit_bound m l
  have valid : l.list.toNat + listBytes m l ≤ 2^64 := listValid
  have noWrap : l.list.toNat + (i+j) < 2^64 := by omega
  have offSmall : i+j < 2^64 := by omega
  apply (publicMask_iff _ _ _).2
  refine .inr (.inl ?_)
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt noWrap,
    Nat.mod_eq_of_lt offSmall]
  omega

set_option maxHeartbeats 1000000 in
private theorem mask_public_entered (os : OS) (load : Load os.profile) (s : State)
    (entered : ReadEntered os load s) :
    let l := layout load s
    let m := memoryBytes s.mem
    ReadEntered os load (restrictState (publicMask m l) (inRegion (listLoan m l)) s) := by
  dsimp only
  let l := layout load s
  let m := memoryBytes s.mem
  let read := publicMask m l
  let write := inRegion (listLoan m l)
  have layoutMask : layout load (restrictState read write s) = l := rfl
  have bytesMask : memoryBytes (restrictState read write s).mem = m :=
    restricted_bytes read write s.mem
  obtain ⟨entry, loans⟩ := entered
  refine ⟨?_, by rw [layoutMask, bytesMask]; exact loans⟩
  refine ⟨by rw [layoutMask, bytesMask]; exact entry.linked, entry.pc, entry.live, ?_, ?_, ?_, ?_, ?_,
    entry.continuation, by rw [layoutMask]; exact entry.continuationAligned⟩
  · intro i
    obtain ⟨aligned, exec, bytes⟩ := entry.image i
    refine ⟨aligned, ?_, ?_⟩
    · exact (exec_unchanged _ _ _ _ _).trans exec
    · change (restrictData read write s.mem).read32 _ = _
      simp only [Memory.read32, restricted_byte] at bytes ⊢
      exact bytes
  · change (restrictData read write s.mem).canRead l.list 1 = true
    have header : read l.list = true := (publicMask_iff _ _ _).2 (.inl rfl)
    rw [restrict_canRead,
      show s.mem.canRead l.list 1 = true from entry.header, permits, header]
    rfl
  · rw [layoutMask, bytesMask]
    change rowAllows (restrictData read write s.mem).canRead l.list (publicReadLimit m l)
    intro i width low high
    have source : s.mem.canRead (l.list + BitVec.ofNat 64 i) width = true :=
      entry.rows i width low high
    rw [restrict_canRead, source, public_mask_rows m l loans.list i width low high]
    rfl
  · rw [layoutMask, bytesMask]
    exact mask_region_write _ _ _ _ loans.list entry.listWrite (fun a => (inRegion_iff _ a).2)
  · rw [layoutMask]
    exact mask_region_read _ _ _ _ loans.request entry.params
      (fun a inside => (publicMask_iff _ _ _).2 (.inr (.inr inside)))

/-- An admitted prefix never reads private header metadata or unused range slots. -/
theorem registered_public_reads (os : OS) :
    AllRuns (registered os) fun load s trace _ =>
      ∀ o ∈ trace, ∀ e ∈ o.data, e.kind = .read → ∀ i < e.width,
        PublicReadByte (memoryBytes s.mem) (layout load s) (e.address + BitVec.ofNat 64 i) := by
  intro load s trace u entered candidate o eventIn e event readEvent i offset
  let l := layout load s
  let m := memoryBytes s.mem
  let read := publicMask m l
  let write := inRegion (listLoan m l)
  obtain ⟨masked, canonical, run, _, complete, abi, _, _⟩ :=
    read_execution os load (restrictState read write s) (mask_public_entered os load s (read_entered os load s entered))
  obtain ⟨t, lifted, maskFinal, observed⟩ := mask_chain read write _ _ run abi.2.2.1 s rfl
  have done : (registered os).complete load s t := by
    rw [maskFinal] at complete
    exact complete
  obtain ⟨tail, eq, _⟩ := prefix_of_complete
    (step := (registered os).step load s) (done := (registered os).complete load s)
    transition_deterministic (registered_terminal os load s) lifted done candidate
  have onCanonical : o ∈ canonical := by rw [eq]; exact List.mem_append_left tail eventIn
  have permitted := observed o onCanonical e event
  simp only [allowedEvent, readEvent] at permitted
  exact (publicMask_iff _ _ _).1 ((permits_iff _ _ _).1 permitted i offset)

end Quic.RangesAdd.ARM64
