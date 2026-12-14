import Proofs.QuicActionARM64Replay

namespace Quic.Action.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract Registered

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000

def actionCount (s : State) : Address := s.mem.read64 (reg s 0 + 16)
def actionExtent (s : State) : Address := s.mem.read64 (reg s 0)
def requested (s : State) : Address := s.mem.read64 (reg s 1 + 8)
def insertion (s : State) : Address := actionCount s + 24
def space (s : State) : Address := actionExtent s - insertion s

def beginTrace (k : Registered.Public) : List InstructionEvent :=
  [readAt k.entry 0 (address k.actions 16), readAt k.entry 1 k.actions,
   ordinary k.entry 2, ordinary k.entry 3, readAt k.entry 4 (address k.request 8),
   ordinary k.entry 5, ordinary k.entry 6]

def prefixState (s : State) : State :=
  let a1 := s.writeReg64 (g 9) (actionCount s)
  let a2 := a1.writeReg64 (g 10) (actionExtent s)
  let a3 := a2.writeReg64 (g 11) (insertion s)
  let a4 := a3.writeReg64 (g 10) (space s)
  let a5 := a4.writeReg64 (g 12) (requested s)
  a5.setPState (flags (space s) (requested s))

theorem geometryPrefix {os : OS} {l : Load os.profile} {s : Input} (e : Entry os l s) :
    (space s.cpu).toNat < (requested s.cpu).toNat ↔ ¬ (key (os := os) l s).fits := by
  have size : (actionExtent s.cpu).toNat = s.extent := e.size
  have admitted := e.geometry.admitted.1
  change listHeader + (actionCount s.cpu).toNat ≤ s.extent at admitted
  rw [← size] at admitted
  have eq := remainingWord (requestSize := requested s.cpu) admitted
  change (space s.cpu).toNat < (requested s.cpu).toNat ↔
    ¬ listHeader + (actionCount s.cpu).toNat + (requested s.cpu).toNat ≤ s.extent
  simpa [space, insertion, size, Nat.not_le] using eq

theorem openScope {os : OS} {l : Load os.profile} {s : Input} (e : Entry os l s) :
    ImageScope l.actualEntry (continuation l) := ⟨e.geometry.codeValid, e.geometry.separateReturn⟩

theorem recordRead {os : OS} {l : Load os.profile} {s : Input} (e : Entry os l s) :
    s.cpu.mem.canRead (reg s.cpu 0 + 16) 8 = true := by
  have ext := e.geometry.admitted.1
  change listHeader + (actionCount s.cpu).toNat ≤ s.extent at ext
  unfold listHeader at ext
  exact e.listReadable 16 8 (by omega)

theorem sizeRead {os : OS} {l : Load os.profile} {s : Input} (e : Entry os l s) :
    s.cpu.mem.canRead (reg s.cpu 0 + 0) 8 = true := by
  have ext := e.geometry.admitted.1
  change listHeader + (actionCount s.cpu).toNat ≤ s.extent at ext
  unfold listHeader at ext
  exact e.listReadable 0 8 (by omega)

theorem begin {os : OS} {l : Load os.profile} {input : Input} (h : Entry os l input) :
    let k := key (os := os) l input
    let s := input.cpu
    Walk k.entry k.returnPC (beginTrace k) s
      (place k.entry (if k.fits then 7 else 23) (prefixState s)) := by
  let b := l.actualEntry
  let s := input.cpu
  let t := continuation l
  let a1 := s.writeReg64 (g 9) (actionCount s)
  let a2 := a1.writeReg64 (g 10) (actionExtent s)
  let a3 := a2.writeReg64 (g 11) (insertion s)
  let a4 := a3.writeReg64 (g 10) (space s)
  let a5 := a4.writeReg64 (g 12) (requested s)
  let a6 := a5.setPState (flags (space s) (requested s))
  have scope := openScope h
  have ci (r : State) (live : r.status = s.status) (mem : r.mem = s.mem) :
      Ready b r := ⟨live ▸ h.active, mem ▸ h.image⟩
  have p0 : Walk b t [readAt b 0 (reg s 0 + 16)] s (place b 1 a1) := by
    refine single scope (ci s rfl rfl) ⟨0, by decide⟩ ?_ ?_ ?_
    · simpa [site, address] using h.pc
    · simp [instructions, observe, ld, evalAddrMode, readAt, reg, h.pc, site, address]
      exact h.pc
    · change (program b).evalInst (ld 9 0 16) s = _
      rw [loaded _ _ _ _ _ (recordRead h)]
      exact advance (by simpa [site, address] using h.pc)
  have p1 : Walk b t [readAt b 1 (reg s 0)] (place b 1 a1) (place b 2 a2) := by
    have r : reg (place b 1 a1) 0 = reg s 0 := by
      simp (disch := decide) only [regPlace, a1, read_writeOther]
    refine single scope (ci _ rfl rfl) ⟨1, by decide⟩ rfl ?_ ?_
    · change observe (ld 10 0) (place b 1 a1) = _
      change InstructionEvent.mk (site b 1) 4 (some (reg (place b 1 a1) 0 + 0#64, 8)) none = _
      rw [r, BitVec.add_zero]
      rfl
    · change (program b).evalInst (ld 10 0) (place b 1 a1) = _
      rw [loaded _ _ _ _ _ (by rw [r]; exact sizeRead h)]
      rw [r, show reg s 0 + (0 : Address) = reg s 0 from BitVec.add_zero _, advance rfl]
      rfl
  have p2 : Walk b t [ordinary b 2] (place b 2 a2) (place b 3 a3) := by
    have r : reg (place b 2 a2) 9 = actionCount s := by
      rw [regPlace, show a2 = a1.writeReg64 (g 10) (actionExtent s) from rfl,
        read_writeOther (by decide), show a1 = s.writeReg64 (g 9) (actionCount s) from rfl,
        read_writeSame (by decide)]
    refine single scope (ci _ rfl rfl) ⟨2, by decide⟩ rfl rfl ?_
    change (program b).evalInst (bump 11 9 24) (place b 2 a2) = _
    rw [bumped, r, advance rfl]
    rfl
  have p3 : Walk b t [ordinary b 3] (place b 3 a3) (place b 4 a4) := by
    have r10 : reg (place b 3 a3) 10 = actionExtent s := by
      simp (disch := decide) only [regPlace, a3, a2, read_writeOther, read_writeSame]
    have r11 : reg (place b 3 a3) 11 = insertion s := by
      simp (disch := decide) only [regPlace, a3, read_writeSame]
    refine single scope (ci _ rfl rfl) ⟨3, by decide⟩ rfl rfl ?_
    change (program b).evalInst (minus 10 10 11) (place b 3 a3) = _
    rw [subtracted, r10, r11, advance rfl]
    rfl
  have p4 : Walk b t [readAt b 4 (reg s 1 + 8)] (place b 4 a4) (place b 5 a5) := by
    have r : reg (place b 4 a4) 1 = reg s 1 := by
      simp (disch := decide) only [regPlace, a4, a3, a2, a1, read_writeOther]
    refine single scope (ci _ rfl rfl) ⟨4, by decide⟩ rfl ?_ ?_
    · change observe (ld 12 1 8) (place b 4 a4) = _
      change InstructionEvent.mk (site b 4) 4 (some (reg (place b 4 a4) 1 + 8, 8)) none = _
      rw [r]
      rfl
    · change (program b).evalInst (ld 12 1 8) (place b 4 a4) = _
      rw [loaded _ _ _ _ _ (by rw [r]; exact h.requestReadable 8 8 (by decide))]
      rw [r, memPlace, advance rfl]
      rfl
  have p5 : Walk b t [ordinary b 5] (place b 5 a5) (place b 6 a6) := by
    have r10 : reg (place b 5 a5) 10 = space s := by
      simp (disch := decide) only [regPlace, a5, a4, read_writeOther, read_writeSame]
    have r12 : reg (place b 5 a5) 12 = requested s := by
      simp (disch := decide) only [regPlace, a5, read_writeSame]
    refine single scope (ci _ rfl rfl) ⟨5, by decide⟩ rfl rfl ?_
    change (program b).evalInst (compare 10 12) (place b 5 a5) = _
    rw [compared, r10, r12, advance rfl]
    rfl
  have p6 : Walk b t [ordinary b 6] (place b 6 a6)
      (place b (if (key (os := os) l input).fits then 7 else 23) a6) := by
    refine single scope (ci _ rfl rfl) ⟨6, by decide⟩ rfl rfl ?_
    change (program b).evalInst (.bCond .CC 68) (place b 6 a6) = _
    have flagsAt : (place b 6 a6).pstate.c = decide ((requested s).toNat ≤ (space s).toNat) :=
      carry _ _
    have chk := geometryPrefix h
    by_cases fit : (key (os := os) l input).fits
    · have ok : (requested s).toNat ≤ (space s).toNat := by
        have fail : ¬ (space s).toNat < (requested s).toNat := fun short => chk.mp short fit
        exact Nat.le_of_not_gt fail
      have cf : (place b 6 a6).pstate.c = true := by simp [flagsAt, ok]
      rw [if_pos fit]
      simp only [Program.evalInst, execInstWithSvc, ConditionHolds, cf, Bool.not_true, if_false]
      rw [advance (pcPlace a6 b 6)]
      rfl
    · have short : (space s).toNat < (requested s).toNat := chk.mpr fit
      have cf : (place b 6 a6).pstate.c = false := by simp [flagsAt, Nat.not_le_of_gt short]
      rw [if_neg fit]
      simp only [Program.evalInst, execInstWithSvc, ConditionHolds, cf, Bool.not_false, if_true]
      simp [place, site, address, State.setPC, BitVec.add_assoc]
  exact p0.append (p1.append (p2.append (p3.append (p4.append (p5.append p6)))))

end Quic.Action.ARM64
