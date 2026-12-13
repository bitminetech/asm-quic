import Proofs.QuicStreamReadX86Cursor

namespace Quic.StreamRead.X86_64

open X86 Quic.Baseline Quic.Put24.Contract
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

structure Cursor (base : Address) (key : Public) (written : Nat) (s : State) : Prop where
  pc : s.cpu.rip = site base 29
  arena : s.cpu.regs.rsi = key.arena
  extent : key.values.arenaExtent = s.cpu.regs.rcx.toNat + 16
  output : s.cpu.regs.r8 = address (destination key).base written
  count : written + s.cpu.regs.r9.toNat = key.values.count

theorem maskCheck (link : Val) : link &&& 7#64 = 0#64 ↔ link.toNat % 8 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and]
  exact Iff.of_eq (congrArg (· = 0) (Nat.and_two_pow_sub_one_eq_mod link.toNat 3))

theorem cursorHeaderFits {base : Address} {k : Public} {written : Nat} {s : State}
    (cursor : Cursor base k written s) :
    headerFits k.values.arenaExtent s.cpu.regs.r11.toNat ↔ HeaderChecks s.cpu := by
  unfold HeaderChecks
  rw [cursor.extent, maskCheck]
  change (0 < s.cpu.regs.r11.toNat ∧ s.cpu.regs.r11.toNat % 8 = 0 ∧
    s.cpu.regs.r11.toNat + 16 ≤ s.cpu.regs.rcx.toNat + 16) ↔ _
  simp only [ne_eq, ← BitVec.toNat_inj, BitVec.le_def]
  change _ ↔ (s.cpu.regs.r11.toNat ≠ 0 ∧ _)
  omega

theorem cursorChunkFits {base : Address} {k : Public} {written : Nat} {s : State}
    (cursor : Cursor base k written s) (hdr : HeaderChecks s.cpu) (next : Nat) :
    chunkFits k.values.arenaExtent s.cpu.regs.r11.toNat s.cpu.regs.rdi.toNat
      ⟨next, (chunkLength s.cpu).toNat⟩ ↔ ChunkChecks s.cpu := by
  unfold ChunkChecks
  rw [cursor.extent]
  have bound := hdr.2.2
  simp only [ne_eq, ← BitVec.toNat_inj, BitVec.le_def, BitVec.toNat_sub_of_le bound]
  change (0 < (chunkLength s.cpu).toNat ∧ (chunkLength s.cpu).toNat ≤ s.cpu.regs.rdi.toNat ∧
    s.cpu.regs.r11.toNat + 16 + (chunkLength s.cpu).toNat ≤ s.cpu.regs.rcx.toNat + 16) ↔
    (chunkLength s.cpu).toNat ≠ 0 ∧
      (chunkLength s.cpu).toNat ≤ s.cpu.regs.rcx.toNat - s.cpu.regs.r11.toNat ∧
      (chunkLength s.cpu).toNat ≤ s.cpu.regs.rdi.toNat
  change s.cpu.regs.r11.toNat ≤ s.cpu.regs.rcx.toNat at bound
  omega

theorem chunkAddressEq {base : Address} {k : Public} {written : Nat} {s : State}
    (cursor : Cursor base k written s) :
    chunkAddress s.cpu = address k.arena s.cpu.regs.r11.toNat := by
  unfold chunkAddress address
  rw [cursor.arena, BitVec.ofNat_toNat, BitVec.setWidth_eq]

structure CursorStep (base stop : Address) (k : Public) (written : Nat) (s t : State) (copies : Nat) : Prop where
  ready : Ready base stop t
  cursor : Cursor base k (written + copies) t
  frame : frame s t
  stack : t.cpu.regs.rsp = s.cpu.regs.rsp
  remaining : t.cpu.regs.rdi.toNat = s.cpu.regs.rdi.toNat - (chunkLength s.cpu).toNat
  link : t.cpu.regs.r11 = nextChunk s.cpu
  skip : t.cpu.regs.r10.toNat = s.cpu.regs.r10.toNat - (chunkLength s.cpu).toNat
  bytes : ∀ i < copies, t.cpu.mem.read (address (destination k).base (written + i)) =
    s.cpu.mem.read (address k.arena (s.cpu.regs.r11.toNat + 16 + s.cpu.regs.r10.toNat + i))
  untouched : ∀ a, (∀ i < copies, a ≠ address (destination k).base (written + i)) →
    t.cpu.mem.read a = s.cpu.mem.read a

theorem destinationDistinct {p : Profile} {k : Public} (g : Geometry p k)
    (fits : destinationFits k.values) {i j : Nat} (hi : i < k.values.count)
    (hj : j < k.values.count)
    (eq : address (destination k).base i = address (destination k).base j) :
    i = j := by
  have valid := g.validDestination
  change k.dst.toNat + k.values.destinationExtent ≤ 2^64 at valid
  have region : destination k = ⟨address k.dst k.values.destinationStart, k.values.count⟩ := if_pos fits
  rw [region, address_add, address_add] at eq
  have same := congrArg BitVec.toNat eq
  change (address k.dst (k.values.destinationStart + i)).toNat =
    (address k.dst (k.values.destinationStart + j)).toNat at same
  unfold destinationFits at fits
  rw [address_toNat _ _ (by omega), address_toNat _ _ (by omega)] at same
  omega

private theorem copyLoanFromGeometry {os : OS} {stop : Address} {k : Public}
    {s : State} {src dst n : Nat} (g : Geometry os.profile k) (fits : destinationFits k.values)
    (ready : Ready k.entry stop s) (pc : s.cpu.rip = site k.entry (if n = 0 then 59 else 51))
    (steps : n = min s.cpu.regs.r9.toNat s.cpu.regs.rdx.toNat)
    (srcReg : s.cpu.regs.rax = address k.arena src) (dstReg : s.cpu.regs.r8 = address (destination k).base dst)
    (source : src+n ≤ k.values.arenaExtent) (target : dst+n ≤ k.values.count) :
    CopyLoan k.entry stop s n := by
  have arena : arenaRegion k ∈ readLoans os.profile k := by simp [readLoans, dataLoans]
  have code : codeRegion os.profile k ∈ readLoans os.profile k := by simp [readLoans]
  have size : (codeRegion os.profile k).size = X86_64.image.length := by cases os <;> rfl
  refine ⟨ready, steps, pc, ?_, ?_, ?_⟩
  · intro i hi j hj
    rw [srcReg, dstReg, address_add, address_add]
    intro eq
    have a := address_within (arenaRegion k) (g.validReads _ arena) (src+i) 1
      (by decide) (by change src+i+1 ≤ k.values.arenaExtent; omega)
    have b := destination_address g fits (show dst+j < k.values.count by omega)
    exact g.separate _ arena _ (eq.symm ▸ b)
      (a.contains (by decide))
  · intro i hi j hj
    rw [dstReg, address_add]
    intro eq
    have a := address_within (codeRegion os.profile k) (g.validReads _ code) j 1
      (by decide) (by rw [size]; omega)
    have b := destination_address g fits (show dst+i < k.values.count by omega)
    exact g.separate _ code _ (eq.symm ▸ b) (a.contains (by decide))
  · intro i hi j hj eq
    rw [dstReg, address_add, address_add] at eq
    have same := destinationDistinct g fits (show dst+i < k.values.count by omega)
      (show dst+j < k.values.count by omega) eq
    omega


def selectionEvents (base : Address) (skip len count : Nat) : List Access :=
  [idle base 45 3, idle base 46 2] ++
  if len ≤ skip then [idle base 61 3, idle base 62 2]
  else [idle base 47 3, idle base 48 2] ++
    if count = 0 then [] else [idle base 49 3, idle base 50 3]

theorem selectEventsMatch (base : Address) (s : Cpu) :
    selectTrace base s = selectionEvents base s.regs.r10.toNat s.regs.rdx.toNat s.regs.r9.toNat := by
  unfold selectTrace selectionEvents
  simp only [BitVec.le_def, show s.regs.r9 = 0 ↔ s.regs.r9.toNat = 0 from BitVec.toNat_inj.symm]

def checkedEvents (k : Public) (skip len count link written : Nat) : List Access :=
  selectionEvents k.entry skip len count ++
  if len ≤ skip ∨ count = 0 then []
  else copyEvents k.entry (address k.arena (link + 16 + skip))
    (address (destination k).base written) count (min count (len - skip)) ++
    [idle k.entry 59 3, idle k.entry 60 2]

theorem validChunk {os : OS} {stop : Address} {k : Public} {written : Nat} {s : State}
    (g : Geometry os.profile k) (fits : destinationFits k.values) (ready : Ready k.entry stop s)
    (cur : Cursor k.entry k written s) (hdr : HeaderChecks s.cpu) (chunk : ChunkChecks s.cpu)
    (skipEmpty : s.cpu.regs.r9 = 0 → s.cpu.regs.r10 = 0) :
    let n := min s.cpu.regs.r9.toNat ((chunkLength s.cpu).toNat - s.cpu.regs.r10.toNat)
    ∃ t, Walk k.entry stop
      (headerTrace k.entry s.cpu ++ checkedEvents k s.cpu.regs.r10.toNat
        (chunkLength s.cpu).toNat s.cpu.regs.r9.toNat s.cpu.regs.r11.toNat written) s t ∧
      CursorStep k.entry stop k written s t n := by
  let b := k.entry
  let head := {s with cpu := afterHeader b s.cpu}
  let selected := {head with cpu := afterSelect b head.cpu}
  let n := min s.cpu.regs.r9.toNat ((chunkLength s.cpu).toNat - s.cpu.regs.r10.toNat)
  have hwalk : Walk b stop (headerTrace b s.cpu) s head := headerWalk ready cur.pc
  obtain ⟨hframe, hmem, hlive, hsp, hdst, hcount, hskip, harena, hextent⟩ := headerStable b s
  have fields : head.cpu.rip = site b 45 ∧ head.cpu.regs.rdi = s.cpu.regs.rdi - chunkLength s.cpu ∧
      head.cpu.regs.rdx = chunkLength s.cpu ∧ head.cpu.regs.r11 = nextChunk s.cpu ∧
      head.cpu.regs.rax = chunkAddress s.cpu + 16 := by
    dsimp only [head, State.cpu]
    simpa only [headerAccept b s.cpu hdr chunk] using headerCheckedRegs b s.cpu
  obtain ⟨hpc, hbudget, hlen, hlink, hsource⟩ := fields
  have readyHead : Ready b stop head := ready.replaceCpu _ hmem (hlive.trans ready.live)
  have swalk : Walk b stop (selectTrace b head.cpu) head selected :=
    selectWalk readyHead hpc
  have strace : selectTrace b head.cpu =
      selectionEvents b s.cpu.regs.r10.toNat (chunkLength s.cpu).toNat s.cpu.regs.r9.toNat := by
    rw [selectEventsMatch, hskip, hlen, hcount]
  obtain ⟨sframe, smem, slive, ssp, sdst, scount, slink, sbudget, sarena, sextent⟩ :=
    selectStable b head
  have readySelected : Ready b stop selected :=
    readyHead.replaceCpu _ smem (slive.trans readyHead.live)
  have remaining : selected.cpu.regs.rdi.toNat = s.cpu.regs.rdi.toNat - (chunkLength s.cpu).toNat := by
    rw [sbudget, hbudget, BitVec.toNat_sub_of_le chunk.2.2]
  have cursorAfter (pc : selected.cpu.rip = site b 29) : Cursor b k written selected := by
    refine ⟨pc, sarena.trans (harena.trans cur.arena), ?_, sdst.trans (hdst.trans cur.output), ?_⟩
    · rw [sextent, hextent]
      exact cur.extent
    · rw [scount, hcount]
      exact cur.count
  have noCopy (zero : n = 0) (pc : selected.cpu.rip = site b 29)
      (skip : selected.cpu.regs.r10.toNat = s.cpu.regs.r10.toNat - (chunkLength s.cpu).toNat) :
      CursorStep b stop k written s selected n := by
    rw [zero]
    refine ⟨readySelected, by simpa using cursorAfter pc, frameTrans hframe sframe,
      ssp.trans hsp, remaining, slink.trans hlink, skip, ?_, ?_⟩
    · intro i hi
      omega
    · intro a _
      rw [smem, hmem]
  have hwhole : head.cpu.regs.rdx ≤ head.cpu.regs.r10 ↔ (chunkLength s.cpu).toNat ≤ s.cpu.regs.r10.toNat := by
    rw [hlen, hskip, BitVec.le_def]
  have hempty : head.cpu.regs.r9 = 0 ↔ s.cpu.regs.r9.toNat = 0 := by
    rw [hcount]
    exact BitVec.toNat_inj.symm
  by_cases whole : (chunkLength s.cpu).toNat ≤ s.cpu.regs.r10.toNat
  · obtain ⟨pc, skip⟩ := selectWhole b head.cpu (hwhole.mpr whole)
    have zero : n = 0 := by simp [n, Nat.sub_eq_zero_of_le whole]
    have skip' : selected.cpu.regs.r10.toNat = s.cpu.regs.r10.toNat - (chunkLength s.cpu).toNat := by
      change (afterSelect b head.cpu).regs.r10.toNat = _
      rw [skip, BitVec.toNat_sub_of_le (hwhole.mpr whole), hskip, hlen]
    refine ⟨selected, ?_, noCopy zero pc skip'⟩
    rw [strace] at swalk
    simpa only [checkedEvents, if_pos (Or.inl whole : _ ∨ s.cpu.regs.r9.toNat = 0),
      List.append_nil] using hwalk.append swalk
  have short : head.cpu.regs.r10 < head.cpu.regs.rdx :=
    BitVec.not_le.mp (fun h => whole (hwhole.mp h))
  by_cases empty : s.cpu.regs.r9.toNat = 0
  · obtain ⟨pc, skip⟩ := selectEmpty b head.cpu short (hempty.mpr empty)
    have zero : n = 0 := by simp [n, empty]
    have oldSkip := skipEmpty (BitVec.toNat_inj.mp empty)
    have skip' : selected.cpu.regs.r10.toNat = s.cpu.regs.r10.toNat - (chunkLength s.cpu).toNat := by
      change (afterSelect b head.cpu).regs.r10.toNat = _
      rw [skip, hskip, oldSkip]
      simp
    refine ⟨selected, ?_, noCopy zero pc skip'⟩
    rw [strace] at swalk
    simpa only [checkedEvents, if_pos (Or.inr empty : _ ∨ _), List.append_nil] using hwalk.append swalk
  obtain ⟨cpc, clen, csrc⟩ := selectPartial b head.cpu short (fun h => empty (hempty.mp h))
  have copiedSteps : n = min selected.cpu.regs.r9.toNat selected.cpu.regs.rdx.toNat := by
    have hdiff : selected.cpu.regs.rdx = head.cpu.regs.rdx - head.cpu.regs.r10 := clen
    rw [scount, hcount, hdiff, BitVec.toNat_sub_of_le (BitVec.le_of_lt short), hskip, hlen]
  have positive : 0 < n := by unfold n; omega
  have src : selected.cpu.regs.rax =
      address k.arena (s.cpu.regs.r11.toNat + 16 + s.cpu.regs.r10.toNat) := by
    change (afterSelect b head.cpu).regs.rax = _
    rw [csrc, hsource, hskip, chunkAddressEq cur, ← address_add, ← address_add]
    simp [address]
  have dst : selected.cpu.regs.r8 = address (destination k).base written :=
    sdst.trans (hdst.trans cur.output)
  have source : s.cpu.regs.r11.toNat + 16 + s.cpu.regs.r10.toNat + n ≤ k.values.arenaExtent := by
    have chunkFits := (cursorChunkFits cur hdr 0).mpr chunk
    have within := chunkFits.2.2
    change s.cpu.regs.r11.toNat + 16 + (chunkLength s.cpu).toNat ≤ k.values.arenaExtent at within
    unfold n
    omega
  have target : written + n ≤ k.values.count := by
    have count := cur.count
    unfold n
    omega
  have loan := copyLoanFromGeometry g fits readySelected
    (by simpa [show n ≠ 0 by omega] using cpc) copiedSteps src dst source target
  obtain ⟨copied, cwalk, result⟩ := copyRange loan
  let t := {copied with cpu := toSite b 29 (xorZero b 60 copied.cpu .r10)}
  have finish : Walk b stop [idle b 59 3, idle b 60 2] copied t := clearSkipWalk result.ready result.pc
  obtain ⟨crc, cbudget, carena, clink, csp⟩ := result.stable
  have resetFrame : frame copied t := ⟨rfl, rfl, rfl⟩
  refine ⟨t, ?_, ?_⟩
  · rw [strace] at swalk
    rw [src, dst, scount, hcount] at cwalk
    unfold checkedEvents
    rw [if_neg (not_or.mpr ⟨whole, empty⟩)]
    simpa only [List.append_assoc] using hwalk.append (swalk.append (cwalk.append finish))
  · have stack : t.cpu.regs.rsp = s.cpu.regs.rsp := csp.trans (ssp.trans hsp)
    have left : t.cpu.regs.rdi.toNat = s.cpu.regs.rdi.toNat - (chunkLength s.cpu).toNat :=
      (congrArg BitVec.toNat cbudget).trans remaining
    refine ⟨result.ready.replaceCpu _ rfl result.ready.live, ?_,
      frameTrans (frameTrans (frameTrans hframe sframe) result.frame) resetFrame,
      stack, left, clink.trans (slink.trans hlink), ?_, ?_, ?_⟩
    · refine ⟨rfl, carena.trans (sarena.trans (harena.trans cur.arena)), ?_, ?_, ?_⟩
      · change k.values.arenaExtent = copied.cpu.regs.rcx.toNat + 16
        rw [crc, sextent, hextent]
        exact cur.extent
      · change copied.cpu.regs.r8 = _
        rw [result.dst, dst, address_add]
      · have consumed := result.count
        rw [scount, hcount] at consumed
        have count := cur.count
        change written + n + copied.cpu.regs.r9.toNat = k.values.count
        omega
    · change 0 = _
      exact (Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge whole))).symm
    · intro i hi
      have out := result.bytes i hi
      rw [dst, src, address_add, address_add, smem, hmem] at out
      exact out
    · intro a away
      change copied.cpu.mem.read a = s.cpu.mem.read a
      rw [result.untouched a (fun i hi => ?_), smem, hmem]
      rw [dst, address_add]
      exact away i hi

end Quic.StreamRead.X86_64
