import Proofs.QuicAllocSlotARM64Scan
import Proofs.QuicAllocSlotARM64Clear

namespace Quic.AllocSlot.ARM64
open Arm64 Quic.Baseline Registered
open Quic.Put24.Contract (Load Profile)

def successMemory (p : Public) (m : Memory) (offset : Nat) : Memory :=
  let slot := p.table + BitVec.ofNat 64 offset
  let header := (m.write32 slot (m.read32 slot + 1)).write32 (slot+4) 1
  (zeroWords slot (p.stride / 8 - 1) header).write64 p.output (BitVec.ofNat 64 offset)

def finalMemory (p : Public) (m : Memory) : Memory :=
  match p.selected with
  | none => m
  | some offset => successMemory p m offset

private theorem ordinary_site (p : Public) (leases : Leases p image.length 0)
    (i : Fin words.length) :
    (Region.mk p.entry image.length).Contains (p.entry + BitVec.ofNat 64 (4 * i.val)) := by
  have hi : i.val < 24 := i.isLt
  have v := leases.valid ⟨p.entry, image.length⟩ (by simp)
  have fit := fitsOffset v (k := 4*i.val) (w := 1)
    (show 4*i.val+1 ≤ image.length by change 4*i.val+1 ≤ 96; omega) (by decide)
  simpa using subregionAccess v fit (k := 0) (by decide)

theorem steps_det {base : Word} {s t u : State}
    (step : Step (program base) s t) (other : Step (program base) s u) : t = u := by
  have noExtern : (program base).externAt? s.pc = none := rfl
  cases step <;> cases other
  all_goals simp_all
  all_goals congr

private theorem site_eq {base : Word} {i j : Fin words.length}
    (eq : base + BitVec.ofNat 64 (4*i.val) = base + BitVec.ofNat 64 (4*j.val)) : i = j := by
  have h : BitVec.ofNat 64 (4*i.val) = BitVec.ofNat 64 (4*j.val) := by
    have q := congrArg (fun x : Word => x - base) eq
    simpa [BitVec.add_comm base, BitVec.add_sub_cancel] using q
  have ii : i.val < 24 := i.isLt
  have jj : j.val < 24 := j.isLt
  have n := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 4*i.val < 2^64 by omega),
    Nat.mod_eq_of_lt (show 4*j.val < 2^64 by omega)] at n
  apply Fin.ext
  omega

theorem unique_return {p : Public} {s t u : State} {xs ys : List Event}
    (leases : Leases p image.length 0)
    (actual : Steps p.entry xs s t) (other : Steps p.entry ys s u)
    (ret : t.pc = p.continuation) (ret' : u.pc = p.continuation) :
    xs = ys ∧ t = u := by
  induction actual generalizing u ys with
  | nil s =>
    cases other with
    | nil => exact ⟨rfl, rfl⟩
    | next start _ _ =>
      exact False.elim (leases.returnOutside (by rw [← ret, start]; apply ordinary_site p leases))
  | @next s s' t i es pc step rest ih =>
    cases other with
    | nil => exact False.elim (leases.returnOutside (by rw [← ret', pc]; apply ordinary_site p leases))
    | @next _ u' _ j es' pc' step' rest' =>
      cases site_eq (pc.symm.trans pc')
      cases steps_det step step'
      obtain ⟨rfl, rfl⟩ := ih rest' ret ret'
      exact ⟨rfl, rfl⟩

private theorem codeApart {p : Public} {r : Region} {address : Word} {w : Nat}
    (rValid : r.Valid) (codeValid : (Region.mk p.entry image.length).Valid)
    (disjoint : r.Disjoint ⟨p.entry, image.length⟩) (fits : RegionFits r address w) :
    CodeApart p.entry address w := by
  intro i hi j hj equal
  have a := subregionAccess rValid fits hi
  have b := fitsOffset codeValid (k := j) (w := 1) (show j+1 ≤ image.length by omega) (by decide)
  have c := subregionAccess codeValid b (k := 0) (by decide)
  apply disjoint _ a
  rw [equal]
  simpa using c

def Preserved (s t : State) : Prop :=
  t.status = s.status ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧
    ∀ r : BitVec 5, 6 ≤ r.toNat → t.regs.read r = s.regs.read r

theorem Preserved.trans {s t u : State} (a : Preserved s t) (b : Preserved t u) : Preserved s u :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1,
    fun r h => (b.2.2.2 r h).trans (a.2.2.2 r h)⟩

private theorem Preserved.link {s t : State} (h : Preserved s t) : reg t 30 = reg s 30 := by
  have r := h.2.2.2 30#5 (by decide)
  simpa [State.readReg64] using r

private theorem preservesOther {s : State} {r : BitVec 5} (h : r.toNat < 6) (value : Word) :
    Preserved s (s.writeReg64 (.gpr r) value) := by
  have nz : r ≠ 31#5 := fun eq => by subst r; contradiction
  refine ⟨by simp [State.writeReg64, nz], by simp [State.writeReg64, nz],
    by simp [State.writeReg64, nz], ?_⟩
  intro i hi
  have difference : i ≠ r := by intro eq; subst i; omega
  simp [State.writeReg64, RegFile.read, RegFile.write, nz, difference]

theorem ScanHead.preserved {p s u i} (h : ScanHead p s u i) (live : s.status = .Running) :
    Preserved s u :=
  ⟨h.live.trans live.symm, h.sp, h.vecs, h.saved⟩


theorem clearPreserved {s t : State} (h : ClearFrame s t) : Preserved s t :=
  ⟨h.1, h.2.1, h.2.2.1, fun r hr => h.2.2.2 r (fun eq => by subst r; contradiction)⟩

private theorem freePreserved (p : Public) (u : State) : Preserved u (freeState p.entry u) := by
  simpa [freeState, Preserved, State.setPC] using preservesOther (s := u) (r := 5) (by decide) 0

private theorem headerPreserved (p : Public) (u : State) : Preserved u (headerState p.entry u) :=
  preservesOther (s := u.setMem (headerMemory u)) (r := 5) (by decide) _

private theorem finishPreserved (u : State) : Preserved u (finishState u) :=
  (preservesOther (s := u.setMem (finishMemory u)) (r := 4) (by decide) _).trans
    (preservesOther (s := atReg (u.setMem (finishMemory u)) 4 (reg u 4 - reg u 0) u.pc)
      (r := 0) (by decide) _)

private theorem failPreserved (u : State) : Preserved u (failedState u) := by
  simpa [failedState, Preserved, State.setPC] using preservesOther (s := u) (r := 0) (by decide) 1

private theorem readOrdinary {p : Public} {address : Word} {w : Nat}
    (lease : Leases p image.length 0) (fit : RegionFits p.tableRegion address w) :
    CodeApart p.entry address w :=
  codeApart (lease.valid _ (by simp)) (lease.valid _ (by simp))
    (lease.tableApart _ (by simp)) fit


private theorem atReg_other (s : State) (dst src : BitVec 5) (value pc : Word) (ne : src ≠ dst) :
    reg (atReg s dst value pc) src = reg s src := by
  by_cases d : dst = 31#5
  · subst dst
    simp [State.readReg64, State.writeReg64, State.setPC]
  · simp [State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write, d, ne]

private theorem clearOther {s t : State} (h : ClearFrame s t) (src : BitVec 5) (ne : src ≠ 2#5) :
    reg t src = reg s src := by
  by_cases d : src = 31#5
  · subst src
    rfl
  · simp [State.readReg64, d, h.2.2.2 src ne]

private theorem setMem_reg (s : State) (m : Memory) (r : BitVec 5) : reg (s.setMem m) r = reg s r := by
  simp [State.readReg64, State.setMem]

private theorem move_to_region (p : Public) (i k w : Nat)
    (valid : p.tableRegion.Valid) (bound : i < p.count) (inside : k + w ≤ p.stride) (width : 0 < w) :
    RegionFits p.tableRegion (p.table + BitVec.ofNat 64 (i*p.stride) + BitVec.ofNat 64 k) w := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact fitsOffset valid (slotExtent bound inside) width

set_option maxHeartbeats 1000000 in
theorem performSuccess {p : Public} {s u : State} (i : Nat)
    (head : ScanHead p s u i) (bound : i < p.count)
    (free : available (tableBytes (bytes s.mem) p.table.toNat) p.stride i = true)
    (lease : Leases p image.length 0) (im : HasImage p.entry s.mem)
    (countFits : p.count < 2^64)
    (read : ∀ a w, RegionFits p.tableRegion a w → s.mem.canRead a w = true)
    (write : ∀ a w, RegionFits p.tableRegion a w → s.mem.canWrite a w = true)
    (out : s.mem.canWrite p.output 8 = true) :
    ∃ t, Steps p.entry (successTrace p (i*p.stride)) u t ∧
      t.pc = reg u 30 ∧ reg t 0 = 0 ∧ t.mem = successMemory p s.mem (i*p.stride) ∧ Preserved u t := by
  let slot := p.table + BitVec.ofNat 64 (i*p.stride)
  have v := lease.valid p.tableRegion (by simp)
  have ss := supportedStride_words lease.stride
  have sw : 8 ≤ p.stride := by omega
  have genFit : RegionFits p.tableRegion slot 4 := by
    simpa using move_to_region p i 0 4 v bound (by omega) (by decide)
  have usedFit : RegionFits p.tableRegion (slot+4) 4 :=
    move_to_region p i 4 4 v bound (by omega) (by decide)
  have hcount : reg u 1 ≠ 0 := by
    rw [head.count]
    intro h
    have q := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at q
    change p.count - i = 0 at q
    omega
  have rused : u.mem.canRead (reg u 4 + 4) 4 = true := by
    rw [head.memory, head.slot]
    exact read _ _ usedFit
  have zused : usedWord u = 0 := by
    rw [freeWord p s.mem i bound lease.stride v] at free
    have f := beq_iff_eq.mp free
    rw [usedWord, head.memory, head.slot]
    exact f
  let f := freeState p.entry u
  have uImage : HasImage p.entry u.mem := by rw [head.memory]; exact im
  have freeRun := scanFree p.entry u uImage head.live head.pc hcount rused zused
  have freeSlot : reg f 4#5 = slot := (atReg_other u 5 4 0 _ (by decide)).trans head.slot
  have freeInputs (j : BitVec 5) (hj : j ≠ 5#5) : reg f j = reg u j :=
    atReg_other u 5 j 0 _ hj
  have freeImage : HasImage p.entry f.mem := uImage
  have genRead : f.mem.canRead (reg f 4#5) 4 = true := by
    rw [freeSlot, show f.mem = s.mem from head.memory]
    exact read _ _ genFit
  have genWrite : f.mem.canWrite (reg f 4#5) 4 = true := by
    rw [freeSlot, show f.mem = s.mem from head.memory]
    exact write _ _ genFit
  have usedWrite : f.mem.canWrite (reg f 4#5 + 4) 4 = true := by
    rw [freeSlot, show f.mem = s.mem from head.memory]
    exact write _ _ usedFit
  have genApart : CodeApart p.entry (reg f 4#5) 4 := by
    rw [freeSlot]
    exact readOrdinary lease genFit
  have usedApart : CodeApart p.entry (reg f 4#5 + 4) 4 := by
    rw [freeSlot]
    exact readOrdinary lease usedFit
  let h := headerState p.entry f
  have hdr := writeHeader p.entry f freeImage head.live rfl genRead genWrite usedWrite genApart
  have hImage : HasImage p.entry h.mem :=
    image_write32 (image_write32 freeImage genApart _) usedApart _
  have headerReg (j : BitVec 5) (hj : j ≠ 5#5) : reg h j = reg u j := by
    exact (atReg_other (f.setMem (headerMemory f)) 5 j 1 _ hj).trans
      ((setMem_reg f (headerMemory f) j).trans (freeInputs j hj))
  let n := p.stride / 8 - 1
  have npos : 0 < n := by dsimp [n]; omega
  have nBound : n < 315 := by dsimp [n]; omega
  have width : reg h 2 = BitVec.ofNat 64 (8*(n+1)) := by
    rw [headerReg 2 (by decide), head.stride]
    congr 1
    dsimp [n]
    omega
  have hGrants : ClearGrants p slot n h.mem := by
    intro j lo hi
    have jFit : RegionFits p.tableRegion (slot + BitVec.ofNat 64 (8*j)) 8 :=
      move_to_region p i (8*j) 8 v bound (by dsimp [n] at hi; omega) (by decide)
    have w := write _ _ jFit
    refine ⟨?_, readOrdinary lease jFit⟩
    change ((f.mem.write32 (reg f 4) (nextGen f)).write32 (reg f 4 + 4) 1).canWrite _ 8 = true
    rw [writable_write32, writable_write32, show f.mem = s.mem from head.memory]
    exact w
  have hSlot : reg h 4 = slot := (headerReg 4 (by decide)).trans head.slot
  obtain ⟨c, cleared, cFrame, cImage, cPC, cMem, cWrite⟩ :=
    clearBody p h slot n nBound hImage head.live (if_neg (Nat.ne_of_gt npos) ▸ rfl) hSlot width hGrants
  have clearReg (j : BitVec 5) (hn : j ≠ 2#5) (hh : j ≠ 5#5) : reg c j = reg u j :=
    (clearOther cFrame j hn).trans (headerReg j hh)
  have cOutput : reg c 3#5 = p.output := (clearReg 3#5 (by decide) (by decide)).trans head.output
  have cWritable : c.mem.canWrite (reg c 3) 8 = true := by
    rw [cWrite, show reg c 3 = p.output from cOutput]
    change ((f.mem.write32 (reg f 4) (nextGen f)).write32 (reg f 4 + 4) 1).canWrite _ 8 = true
    rw [writable_write32, writable_write32, show f.mem = s.mem from head.memory]
    exact out
  have cApart : CodeApart p.entry (reg c 3) 8 := by
    rw [show reg c 3 = p.output from cOutput]
    exact codeApart (lease.valid _ (by simp)) (lease.valid _ (by simp))
      (lease.outputApart _ (by simp)) ⟨Nat.le_refl _, Nat.le_refl _⟩
  have final := finish p.entry c cImage (cFrame.1.trans head.live) cPC cWritable cApart
  have pcFinal : (finishState c).pc = reg u 30 := clearReg 30 (by decide) (by decide)
  have statusFinal : reg (finishState c) 0 = 0 := by
    simp [finishState, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]
  have memFinal : (finishState c).mem = successMemory p s.mem (i*p.stride) := by
    have addr : reg c 4 = slot := (clearReg 4 (by decide) (by decide)).trans head.slot
    have start : reg c 0 = p.table := (clearReg 0 (by decide) (by decide)).trans head.base
    change c.mem.write64 (reg c 3#5) (reg c 4 - reg c 0) = _
    rw [cMem, cOutput, addr, start]
    have diff : slot - p.table = BitVec.ofNat 64 (i*p.stride) := by
      unfold slot
      rw [BitVec.add_comm]
      exact BitVec.add_sub_cancel _ _
    rw [diff]
    change (zeroWords slot n (headerMemory f)).write64 _ _ = _
    have hd : headerMemory f = (s.mem.write32 slot (s.mem.read32 slot + 1)).write32 (slot+4) 1 := by
      change (f.mem.write32 (reg f 4#5) (f.mem.read32 (reg f 4#5) + 1)).write32 (reg f 4#5 + 4) 1 = _
      rw [freeSlot, show f.mem = s.mem from head.memory]
    rw [hd]
    rfl
  refine ⟨finishState c, ?_, pcFinal, statusFinal, memFinal,
    ((freePreserved p u).trans (headerPreserved p f)).trans
      ((clearPreserved cFrame).trans (finishPreserved c))⟩
  have ub : reg u 4#5 = slot := head.slot
  have startRun := steps_append freeRun hdr
  have right := steps_append cleared final
  have ready := steps_append startRun right
  simpa [successTrace, event, slot, n, ub, freeSlot, cOutput] using ready


set_option maxHeartbeats 1500000 in
theorem callExists {profile : Profile} (load : Load profile) (s : State) (entry : LoadedEntry load s) :
    let p := key load.actualEntry s
    ∃ t, Steps p.entry (trace p) s t ∧ t.pc = p.continuation ∧
      reg t 0 = (status p.selected).toBitVec ∧
      t.mem = finalMemory p s.mem ∧ Preserved s t := by
  let p := key load.actualEntry s
  have leases : Leases p image.length 0 := entry.leases
  have sel : p.selected = select (tableBytes (bytes s.mem) p.table.toNat) p.count p.stride := by simp only [p, key, publicKey]
  obtain ⟨pre, h⟩ := scanPreload entry
  cases hsel : p.selected with
  | none =>
    have freeNone := (select_none_iff (tableBytes (bytes s.mem) p.table.toNat) p.count p.stride).mp
      (sel.symm.trans hsel)
    obtain ⟨u, scan, head⟩ := scanPrefix (p := p) p.count h (by simp) leases entry.image entry.tableRead
      (fun i _ hi => freeNone i (by simpa using hi))
    have n : reg u 1 = 0 := by
      rw [head.count]
      simp
    have im : HasImage p.entry u.mem := by rw [head.memory]; exact entry.image
    let t := failedState u
    have run := scanFull p.entry u im head.live head.pc n
    have traced : Steps p.entry (trace p) s t := by
      have tail : Steps p.entry [event p 3, event p 22, event p 23] u t := run
      simpa [trace, hsel] using steps_append (steps_append pre scan) tail
    have pcT : t.pc = p.continuation := (head.preserved entry.live).link
    have statusT : reg t 0 = (status p.selected).toBitVec := by
      rw [hsel]
      rfl
    have memT : t.mem = finalMemory p s.mem := by
      simp [finalMemory, hsel, t, failedState, State.setPC, State.writeReg64, head.memory]
    exact ⟨t, traced, pcT, statusT, memT, (head.preserved entry.live).trans (failPreserved u)⟩
  | some offset =>
    obtain ⟨i, loc, bound, free, before⟩ := select_spec _ _ _ _ (sel.symm.trans hsel)
    have iEq : (p.selected.map (· / p.stride)).getD p.count = i := by
      rw [hsel, loc]
      change i * p.stride / p.stride = i
      rw [Nat.mul_comm, Nat.mul_div_cancel_left _ (supportedStride_pos leases.stride)]
    obtain ⟨u, scan, head⟩ := scanPrefix (p := p) i h (by omega) leases entry.image entry.tableRead
      (fun j _ hj => before j (by simpa using hj))
    have extent := leases.valid p.tableRegion (by simp)
    have countSmall : p.count < 2^64 := by
      have total : p.table.toNat + p.tableRegion.size ≤ 2^64 := extent
      have enough : 2 ≤ p.stride := by rcases leases.stride with e | e <;> omega
      have dbl : p.count * 2 ≤ p.tableRegion.size := Nat.mul_le_mul_left _ enough
      omega
    obtain ⟨t, run, pcT, statusT, memT, frameT⟩ :=
      performSuccess i (by simpa using head) bound free leases entry.image countSmall entry.tableRead
        entry.tableWrite entry.outputWrite
    have traced : Steps p.entry (trace p) s t := by
      unfold trace
      rw [iEq, hsel, loc]
      exact steps_append (steps_append pre scan) run
    have pcEq : t.pc = p.continuation := pcT.trans (head.preserved entry.live).link
    have statusEq : reg t 0 = (status p.selected).toBitVec := by
      rw [hsel, statusT]; rfl
    have memEq : t.mem = finalMemory p s.mem := by
      rw [memT, finalMemory, hsel, loc]
    exact ⟨t, traced, pcEq, statusEq, memEq, (head.preserved entry.live).trans frameT⟩

end Quic.AllocSlot.ARM64
