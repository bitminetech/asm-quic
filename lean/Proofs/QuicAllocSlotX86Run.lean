import Proofs.QuicAllocSlotX86Body

namespace Quic.AllocSlot.X86_64
open X86 Quic.Baseline Registered
open Quic.Put24.Contract (Load)

theorem site_lt (off : Nat) (h : off ∈ sites) : off < image.length := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem ordinary_site (p : Public) (l : Leases p image.length 8) (off : Nat) (h : off ∈ sites) :
    (Region.mk p.entry image.length).Contains (addr p.entry off) := by
  have v := l.valid ⟨p.entry, image.length⟩ (by simp)
  exact (by
    simpa [addr] using subregionAccess v (fitsOffset v (k := off) (w := 1)
      (site_lt off h) (by decide)) (k := 0) (by decide))

private theorem site_eq {base : Val} {i j : Nat} (hi : i ∈ sites) (hj : j ∈ sites)
    (h : addr base i = addr base j) : i = j := by
  have lt : image.length < 2^64 := by decide
  have eq : BitVec.ofNat 64 i = BitVec.ofNat 64 j := by
    unfold addr at h
    simpa only [BitVec.add_comm base, BitVec.add_sub_cancel] using congrArg (fun x : Val => x-base) h
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (site_lt i hi) lt),
    Nat.mod_eq_of_lt (Nat.lt_trans (site_lt j hj) lt)] using congrArg BitVec.toNat eq

theorem unique_return {p : Public} {s t u : Cpu} {xs ys : List Event}
    (lease : Leases p image.length 8)
    (a : Steps p.entry xs s t) (b : Steps p.entry ys s u)
    (ret : t.rip = p.continuation) (ret' : u.rip = p.continuation) : xs = ys ∧ t = u := by
  induction a generalizing u ys with
  | nil s =>
    cases b with
    | nil => exact ⟨rfl, rfl⟩
    | next site pc _ _ _ =>
      exact False.elim (lease.returnOutside (ret ▸ pc ▸ ordinary_site p lease _ site))
  | @next src _ i ins _ si pc live fetched _ ih =>
    cases b with
    | nil =>
      exact False.elim (lease.returnOutside (ret' ▸ pc ▸ ordinary_site p lease _ si))
    | @next _ _ j ins' _ sj pc' _ fetched' rest' =>
      cases site_eq si sj (pc.symm.trans pc')
      cases Option.some.inj (fetched.symm.trans fetched')
      obtain ⟨rfl, rfl⟩ := ih rest' ret ret'
      exact ⟨rfl, rfl⟩

theorem codeApart {p : Public} {r : Region} {a : Val} {w : Nat}
    (lease : Leases p image.length 8) (valid : r.Valid)
    (away : r.Disjoint ⟨p.entry, image.length⟩) (fit : RegionFits r a w) :
    CodeApart p.entry a w := by
  intro i hi j hj eq
  have code := lease.valid ⟨p.entry, image.length⟩ (by simp)
  have codeFit := fitsOffset code (k := j) (w := 1) hj (by decide)
  apply away _ (subregionAccess valid fit hi)
  rw [eq]
  simpa [addr] using subregionAccess code codeFit (k := 0) (by decide)

def StackApart (p : Public) (a : Val) (w : Nat) : Prop :=
  ∀ i < w, ∀ j < 8, a + BitVec.ofNat 64 i ≠ p.stack + BitVec.ofNat 64 j

theorem stackApart {p : Public} {r : Region} {a : Val} {w : Nat}
    (lease : Leases p image.length 8) (valid : r.Valid)
    (away : r.Disjoint ⟨p.stack, 8⟩) (fit : RegionFits r a w) :
    StackApart p a w := by
  intro i hi j hj eq
  have stack := lease.valid ⟨p.stack, 8⟩ (by simp)
  have stackFit := fitsOffset stack (k := j) (w := 1) hj (by decide)
  apply away _ (subregionAccess valid fit hi)
  rw [eq]
  simpa using subregionAccess stack stackFit (k := 0) (by decide)

theorem writeStack (p : Public) (m : Mem) (a v : Val) (size : Size)
    (apart : StackApart p a size.bytes) :
    (m.writeSize size a v).readSize .q p.stack = m.readSize .q p.stack := by
  unfold Mem.readSize Mem.writeSize
  apply Mem.readN_congr
  intro j hj
  apply writeN_other
  intro i hi
  exact (apart i hi j hj).symm

theorem clearStack (p : Public) (m : Mem) (slot : Val) (n : Nat)
    (apart : ∀ j, 1 ≤ j → j ≤ n → StackApart p (slot+BitVec.ofNat 64 (8*j)) 8) :
    (zeroWords slot n m).readSize .q p.stack = m.readSize .q p.stack := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [zeroWords, ih _ (fun j lo hi => apart j lo (by omega))]
    exact writeStack p m _ 0 .q (apart (n+1) (by omega) (by omega))

def genValue (m : Mem) (slot : Val) : Val :=
  Value.trunc .d (Flags.addResult .d (Value.trunc .d (Value.trunc .d (m.readSize .d slot))) 1)

def headerMemory (m : Mem) (slot : Val) : Mem :=
  (m.writeSize .d slot (genValue m slot)).writeSize .d (slot+4) 1

def successMemory (p : Public) (m : Mem) (offset : Nat) : Mem :=
  let slot := p.table + BitVec.ofNat 64 offset
  (zeroWords slot (p.stride/8-1) (headerMemory m slot)).writeSize .q p.output (BitVec.ofNat 64 offset)

def finalMemory (p : Public) (m : Mem) : Mem :=
  match p.selected with
  | none => m
  | some offset => successMemory p m offset

theorem move_to_region (p : Public) (i k w : Nat)
    (valid : p.tableRegion.Valid) (bound : i < p.count) (inside : k+w ≤ p.stride) (width : 0 < w) :
    RegionFits p.tableRegion (p.table+BitVec.ofNat 64 (i*p.stride)+BitVec.ofNat 64 k) w := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact fitsOffset valid (slotExtent bound inside) width

private theorem headerFrame (p : Public) (s : Cpu) : BodyFrame s (afterHeader p.entry (checked s p.entry)) := by
  refine ⟨⟨rfl, ?_⟩, rfl, rfl, rfl, rfl⟩
  intro r h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem succeededSaved (s : Cpu) : Saved s (succeeded s) := by
  refine ⟨rfl, ?_⟩
  intro r h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem failedSaved (p : Public) (s : Cpu) : Saved s (failed s p.entry) := by
  refine ⟨rfl, ?_⟩
  intro r h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

set_option maxHeartbeats 2500000 in
theorem performSuccess {p : Public} {s u : Cpu} {i : Nat} (head : ScanHead p s u i)
    (hi : i < p.count) (countFits : p.count < 2^64)
    (free : available (tableBytes (bytes s.mem) p.table.toNat) p.stride i = true)
    (lease : Leases p image.length 8) (im : HasImage p.entry s.mem) (live : s.ms = none)
    (canon : ∀ off ∈ sites, canonical (addr p.entry off) = true)
    (target : canonical p.continuation = true) (link : s.mem.readSize .q p.stack = p.continuation) :
    ∃ t, Steps p.entry (successTrace p (i*p.stride)) u t ∧
      t.rip = p.continuation ∧ t.regs.rax = 0 ∧ t.regs.rsp = p.stack+8 ∧
      t.mem = successMemory p s.mem (i*p.stride) ∧ Saved s t := by
  let slot := p.table + BitVec.ofNat 64 (i*p.stride)
  let v := checked u p.entry
  let h := afterHeader p.entry v
  let n := p.stride/8-1
  have tableValid := lease.valid p.tableRegion (by simp)
  have outputValid := lease.valid p.outputRegion (by simp)
  have ss := supportedStride_words lease.stride
  have npos : 0 < n := by dsimp [n]; omega
  have nbound : n < 315 := by dsimp [n]; omega
  have nonzero : u.regs.rsi ≠ 0 := by
    rw [head.count]
    intro eq
    have z := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at z
    change p.count-i = 0 at z
    omega
  have uImage : HasImage p.entry u.mem := head.mem.symm ▸ im
  have uLive : u.ms = none := head.saved.1.trans live
  have check := check_steps p u uImage uLive head.pc nonzero
  have vSlot : v.regs.r8 = slot := head.slot
  have genFit : RegionFits p.tableRegion slot 4 := by
    have e : i*p.stride + 4 ≤ p.tableRegion.size :=
      by simpa only [Nat.add_zero] using (slotExtent hi (by omega : 0+4 ≤ p.stride))
    exact fitsOffset tableValid e (by decide)
  have usedFit := occupiedFit p lease hi
  have genAway : CodeApart p.entry slot 4 :=
    codeApart lease tableValid (lease.tableApart _ (by simp)) genFit
  have usedAway : CodeApart p.entry (slot+4) 4 :=
    codeApart lease tableValid (lease.tableApart _ (by simp)) usedFit
  have hdr := header_steps p v uImage uLive (checkedPC p u)
    ((checkedFree head lease hi).trans free) (canon 29 (by decide)) (vSlot.symm ▸ genAway)
  have hMem : h.mem = headerMemory s.mem slot := by
    change headerMemory u.mem u.regs.r8 = _
    rw [head.mem, head.slot]
  have hImage : HasImage p.entry h.mem := by
    rw [hMem]
    exact image_write _ _ _ _ .d (image_write _ _ _ _ .d im genAway) usedAway
  have headerKeep : BodyFrame u h := headerFrame p u
  have hPC : h.rip = addr p.entry (if n = 0 then 63 else 45) := by
    rw [if_neg (Nat.ne_of_gt npos)]
    change addr p.entry 29 + 3#64 + 2#64 + 3#64 + 8#64 = addr p.entry 45
    unfold addr
    bv_omega
  have hWidth : h.regs.rdx = BitVec.ofNat 64 (8*(n+1)) := by
    change u.regs.rdx = _
    rw [head.stride]
    congr 1
    dsimp [n]
    omega
  have bodyFit (j : Nat) (hj : j ≤ n) :
      RegionFits p.tableRegion (slot+BitVec.ofNat 64 (8*j)) 8 :=
    move_to_region p i (8*j) 8 tableValid hi (by dsimp [n] at hj; omega) (by decide)
  have bodyAway (j : Nat) (_ : 1 ≤ j) (hj : j ≤ n) :
      CodeApart p.entry (slot+BitVec.ofNat 64 (8*j)) 8 :=
    codeApart lease tableValid (lease.tableApart _ (by simp)) (bodyFit j hj)
  obtain ⟨c, clear, frame, cImage, cPC, cMem⟩ :=
    clearBody p h slot n nbound hImage uLive hPC (headerKeep.slot.trans head.slot) hWidth
      bodyAway (canon 45 (by decide))
  have keep := headerKeep.trans frame
  have cOutput : c.regs.rcx = p.output := keep.out.trans head.out
  have cStack : c.regs.rsp = p.stack := keep.stack.trans head.stack
  have cSlot : c.regs.r8 = slot := keep.slot.trans head.slot
  have cTable : c.regs.rdi = p.table := keep.base.trans head.table
  have outFit : RegionFits p.outputRegion p.output 8 := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have outAway := codeApart lease outputValid (lease.outputApart _ (by simp)) outFit
  have outStack := stackApart lease outputValid (lease.outputApart _ (by simp)) outFit
  have tableStack := lease.tableApart ⟨p.stack, 8⟩ (by simp)
  have rr : (storeOffset (computeOffset c)).mem.readSize .q c.regs.rsp = p.continuation := by
    change (c.mem.writeSize .q c.regs.rcx (c.regs.r8-c.regs.rdi)).readSize .q c.regs.rsp = _
    rw [cOutput, cStack, writeStack p _ _ _ .q outStack, cMem, hMem]
    rw [clearStack p _ slot n (fun j _ hj => stackApart lease tableValid tableStack (bodyFit j hj))]
    unfold headerMemory
    rw [writeStack p _ _ _ .d (stackApart lease tableValid tableStack usedFit),
      writeStack p _ _ _ .d (stackApart lease tableValid tableStack genFit)]
    exact link
  have exit := exit_steps p c cImage (keep.saved.1.trans uLive) cPC (cOutput.symm ▸ outAway) (rr.symm ▸ target)
  have memFinal : (succeeded c).mem = successMemory p s.mem (i*p.stride) := by
    change c.mem.writeSize .q c.regs.rcx (c.regs.r8-c.regs.rdi) = _
    rw [cOutput, cSlot, cTable, cMem, hMem]
    have offset : slot - p.table = BitVec.ofNat 64 (i*p.stride) := by
      unfold slot
      rw [BitVec.add_comm]
      exact BitVec.add_sub_cancel _ _
    rw [offset]
    rfl
  refine ⟨succeeded c, ?_, rr, rfl, congrArg (fun x : Val => x+8) cStack, memFinal,
    head.saved.trans (keep.saved.trans (succeededSaved c))⟩
  have ready := steps_append (steps_append check hdr) (steps_append clear exit)
  simpa only [successTrace, ← head.slot, ← vSlot, v, ← cOutput, ← cStack, key,
    List.cons_append, List.nil_append, List.append_assoc] using ready

set_option maxHeartbeats 2500000 in
theorem callExists {profile} (load : Load profile) (s : Cpu) (entry : LoadedEntry load s) :
    let p := key load.actualEntry s
    ∃ t, Steps p.entry (trace p) s t ∧ t.rip = p.continuation ∧
      t.regs.rax = (status p.selected).toBitVec ∧ t.regs.rsp = s.regs.rsp+8 ∧
      t.mem = finalMemory p s.mem ∧ Saved s t := by
  let p := key load.actualEntry s
  have leases : Leases p image.length 8 := entry.leases
  have sel : p.selected = select (tableBytes (bytes s.mem) p.table.toNat) p.count p.stride := by
    simp only [p, key, publicKey]
  have h := preload_head load s entry
  have pre := preload_steps load.actualEntry s entry.image entry.live entry.pc
  have extent := leases.valid p.tableRegion (by simp)
  have countSmall : p.count < 2^64 := by
    have total : p.table.toNat + p.tableRegion.size ≤ 2^64 := extent
    have enough : 2 ≤ p.stride := by rcases leases.stride with e | e <;> omega
    have dbl : p.count * 2 ≤ p.tableRegion.size := Nat.mul_le_mul_left _ enough
    omega
  obtain ⟨edge, site, _, _, continuation, _⟩ := entry.linked
  have target : canonical p.continuation = true := by
    have eq : p.continuation = returnPC load := continuation
    rw [eq]
    exact entry.canonicalReturn
  have link : s.mem.readSize .q p.stack = p.continuation := rfl
  have canon : ∀ off ∈ sites, canonical (addr p.entry off) = true := entry.canonicalCode
  cases hsel : p.selected with
  | none =>
    have full := (select_none_iff (tableBytes (bytes s.mem) p.table.toNat) p.count p.stride).mp
      (sel.symm.trans hsel)
    obtain ⟨u, scan, head⟩ := scanPrefix leases entry.image entry.live (canon 9 (by decide))
      countSmall p.count h (by simp) (fun i _ hi => full i (by simpa using hi))
    have head : ScanHead p s u p.count := by simpa only [Nat.zero_add] using head
    have zero : u.regs.rsi = 0 := by rw [head.count, Nat.sub_self]; rfl
    have imU : HasImage p.entry u.mem := head.mem.symm ▸ entry.image
    have dest : u.mem.readSize .q u.regs.rsp = p.continuation := by rw [head.mem, head.stack, link]
    have ret := exhausted_steps p u imU (head.saved.1.trans entry.live) head.pc zero head.stack
      (dest.symm ▸ target) (canon 72 (by decide))
    refine ⟨failed u p.entry, ?_, dest, ?_, congrArg (fun x : Val => x+8) head.stack, ?_,
      head.saved.trans (failedSaved p u)⟩
    · have ready := steps_append (steps_append pre scan) ret
      change Steps p.entry (trace p) s _
      unfold trace
      rw [hsel]
      simpa only [Option.map_none, Option.getD_none, List.append_assoc] using ready
    · rw [hsel]
      rfl
    · unfold finalMemory
      rw [hsel]
      exact head.mem
  | some offset =>
    obtain ⟨i, loc, bound, free, prior⟩ := select_spec _ _ _ _ (sel.symm.trans hsel)
    have iEq : (p.selected.map (· / p.stride)).getD p.count = i := by
      rw [hsel, loc]
      change i*p.stride / p.stride = i
      rw [Nat.mul_comm, Nat.mul_div_cancel_left _ (supportedStride_pos leases.stride)]
    obtain ⟨u, scan, head⟩ := scanPrefix leases entry.image entry.live (canon 9 (by decide))
      countSmall i h (by omega) (fun j _ hj => prior j (by simpa using hj))
    obtain ⟨t, run, pc, result, sp, mem, saved⟩ :=
      performSuccess (by simpa only [Nat.zero_add] using head)
        bound countSmall free leases entry.image entry.live canon target link
    refine ⟨t, ?_, pc, ?_, sp, ?_, saved⟩
    · change Steps p.entry (trace p) s t
      unfold trace
      rw [iEq, hsel, loc]
      simpa only [List.append_assoc] using steps_append (steps_append pre scan) run
    · rw [hsel, result]
      rfl
    · rw [mem, finalMemory, hsel, loc]

end Quic.AllocSlot.X86_64
