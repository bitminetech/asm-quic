import Proofs.QuicConnFindODCIDARM64Steps

namespace Quic.ConnFindODCID.ARM64

open Arm64 Quic.Put24.Contract Registered

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

def eventsAt (base : Word) (pcs : List Nat) (data : List Event) : Trace :=
  ⟨pcs.map (fun i => ⟨.fetch,ip base i,4⟩),data⟩

def mread (s : State) (r : BitVec 5) (off : Word) : Word :=
  s.mem.read64 (s.readReg64 (g r) + off)

def rload (s : State) (dst src : BitVec 5) (off : Word) : State :=
  (s.writeReg64 (g dst) (mread s src off)).advancePC

def cmpi (s : State) (r : BitVec 5) (imm : Word) : State :=
  (s.setPState (cmpFlags (s.readReg64 (g r)) imm)).advancePC

def cmpr (s : State) (a b : BitVec 5) : State :=
  (s.setPState (cmpFlags (s.readReg64 (g a)) (s.readReg64 (g b)))).advancePC

def rwrite (s : State) (dst : BitVec 5) (value : Word) : State :=
  (s.writeReg64 (g dst) value).advancePC

structure Ready (base target : Word) (i : Nat) (s : State) : Prop where
  pc : s.pc = ip base i
  code : HasImage base s.mem
  running : s.status = .Running
  distinct : ∀ j, j < words.length → ip base j ≠ target

theorem via {base target : Word} {s t : State} (i : Fin words.length)
    (h : Ready base target i.val s)
    (eval : (program base).evalInst (atSite i) s = t) :
    Prefix (program base) target s (instructionTrace s (atSite i)) t :=
  one i h.code h.running h.pc (h.distinct i.val i.isLt) eval

theorem Ready.next {base target : Word} {i j : Nat} {s t : State}
    (h : Ready base target i s) (pc : t.pc = ip base j)
    (mem : t.mem = s.mem) (running : t.status = s.status) :
    Ready base target j t :=
  ⟨pc,mem ▸ h.code,running ▸ h.running,h.distinct⟩

private theorem ip_succ (base : Word) (i : Nat) : ip base i + 4 = ip base (i+1) := by
  simp [ip, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

theorem execCapacity {base target : Word} {s : State}
    (h : Ready base target 0 s) (allowed : s.mem.canRead (s.readReg64 (g 4)) 8 = true) :
    let t := cmpi (rload s 9 4 0) 9 32
    let j := if (mread s 4 0).toNat < 32 then 57 else 3
    let u := t.setPC (ip base j)
    Prefix (program base) target s (eventsAt base [0,1,2] [⟨.read,s.readReg64 (g 4),8⟩]) u ∧
      Ready base target j u := by
  let q := rload s 9 4 0
  let t := cmpi q 9 32
  let j := if (mread s 4 0).toNat < 32 then 57 else 3
  let u := t.setPC (ip base j)
  have qpc : q.pc = ip base 1 := by
    change s.pc + 4 = _
    rw [h.pc, ip_succ]
  have tpc : t.pc = ip base 2 := by
    change q.pc + 4 = _
    rw [qpc, ip_succ]
  have hq := h.next qpc rfl rfl
  have ht := hq.next tpc rfl rfl
  have a := via ⟨0, by decide⟩ h (t := q) (by
    change (program base).evalInst (.ldr .W64 .X64 false (g 9) (.Offset (g 4) 0)) s = q
    exact load64 _ _ _ _ _ (by simpa using allowed))
  have b := via ⟨1, by decide⟩ hq (t := t) (by
    change (program base).evalInst (.addSubImm .W64 .SUBS .xzr (g 9) 32 false) q = t
    exact cmpImm _ _ _ _)
  have c := via ⟨2, by decide⟩ ht (t := u) (by
    change (program base).evalInst (.bCond .CC 220) t = u
    have qreg : q.readReg64 (g 9) = mread s 4 0 := by
      simp [q, rload, g, State.readReg64, State.readReg, State.advancePC,
        State.setPC, State.writeReg64, State.writeReg, RegFile.read, RegFile.write]
    have flag : t.pstate.c = decide (32 ≤ (mread s 4 0).toNat) := by
      change (cmpFlags (q.readReg64 (g 9)) 32).c = _
      rw [qreg, cmpCarry]
      rfl
    change (if !t.pstate.c then t.setPC (t.pc + 220) else t.advancePC) = u
    rw [flag]
    by_cases short : (mread s 4 0).toNat < 32
    · have yes : ¬32 ≤ (mread s 4 0).toNat := by omega
      have branch : j = 57 := if_pos short
      unfold u
      rw [branch, decide_eq_false yes]
      simp [tpc, ip, BitVec.add_assoc]
    · have no : 32 ≤ (mread s 4 0).toNat := by omega
      have branch : j = 3 := if_neg short
      unfold u
      rw [branch, decide_eq_true no]
      simp [tpc, State.advancePC, State.setPC, ip, BitVec.add_assoc])
  refine ⟨?_,ht.next (s := t) (t := u) rfl rfl rfl⟩
  simpa [TraceAppend, instructionTrace, observe, atSite, instructions, eventsAt, h.pc, qpc, tpc]
    using (a.append (b.append c))

theorem execLength {base target : Word} {s : State}
    (h : Ready base target 3 s) (allowed : s.mem.canRead (s.readReg64 (g 0)) 8 = true) :
    let t := cmpi (rload s 10 0 0) 10 20
    let j := if 20 < (mread s 0 0).toNat then 59 else 6
    let u := t.setPC (ip base j)
    Prefix (program base) target s (eventsAt base [3,4,5] [⟨.read,s.readReg64 (g 0),8⟩]) u ∧
      Ready base target j u := by
  let q := rload s 10 0 0
  let t := cmpi q 10 20
  let j := if 20 < (mread s 0 0).toNat then 59 else 6
  let u := t.setPC (ip base j)
  have qpc : q.pc = ip base 4 := by
    change s.pc + 4 = _
    rw [h.pc, ip_succ]
  have tpc : t.pc = ip base 5 := by
    change q.pc + 4 = _
    rw [qpc, ip_succ]
  have hq := h.next qpc rfl rfl
  have ht := hq.next tpc rfl rfl
  have a := via ⟨3, by decide⟩ h (t := q) (by
    change (program base).evalInst (.ldr .W64 .X64 false (g 10) (.Offset (g 0) 0)) s = q
    exact load64 _ _ _ _ _ (by simpa using allowed))
  have b := via ⟨4, by decide⟩ hq (t := t) (by
    change (program base).evalInst (.addSubImm .W64 .SUBS .xzr (g 10) 20 false) q = t
    exact cmpImm _ _ _ _)
  have c := via ⟨5, by decide⟩ ht (t := u) (by
    change (program base).evalInst (.bCond .HI 216) t = u
    have qreg : q.readReg64 (g 10) = mread s 0 0 := by
      simp [q, rload, g, State.readReg64, State.readReg, State.advancePC,
        State.setPC, State.writeReg64, State.writeReg, RegFile.read, RegFile.write]
    have carry : t.pstate.c = decide (20 ≤ (mread s 0 0).toNat) := by
      change (cmpFlags (q.readReg64 (g 10)) 20).c = _
      rw [qreg, cmpCarry]
      rfl
    have zero : t.pstate.z = decide (mread s 0 0 = 20) := by
      change (cmpFlags (q.readReg64 (g 10)) 20).z = _
      rw [qreg, cmpZero]
    change (if t.pstate.c && !t.pstate.z then t.setPC (t.pc + 216) else t.advancePC) = u
    rw [carry,zero]
    by_cases over : 20 < (mread s 0 0).toNat
    · have le : 20 ≤ (mread s 0 0).toNat := by omega
      have neq : mread s 0 0 ≠ 20 := by
        intro e
        rw [e] at over
        contradiction
      have branch : j = 59 := if_pos over
      unfold u
      rw [branch, decide_eq_true le, decide_eq_false neq]
      simp [tpc, ip, BitVec.add_assoc]
    · have branch : j = 6 := if_neg over
      unfold u
      rw [branch]
      by_cases le : 20 ≤ (mread s 0 0).toNat
      · have eq : mread s 0 0 = 20 := by
          apply BitVec.eq_of_toNat_eq
          change (mread s 0 0).toNat = 20
          omega
        rw [decide_eq_true le,decide_eq_true eq]
        simp [tpc, State.advancePC, State.setPC, ip, BitVec.add_assoc]
      · rw [decide_eq_false le]
        simp [tpc, State.advancePC, State.setPC, ip, BitVec.add_assoc])
  refine ⟨?_,ht.next (s := t) (t := u) rfl rfl rfl⟩
  simpa [TraceAppend, instructionTrace, observe, atSite, instructions, eventsAt, h.pc, qpc, tpc]
    using (a.append (b.append c))

theorem eventsAt_append (base : Word) (a b : List Nat) (x y : List Event) :
    TraceAppend (eventsAt base a x) (eventsAt base b y) = eventsAt base (a ++ b) (x ++ y) := by
  simp [TraceAppend, eventsAt]

theorem linear {base target : Word} {s t : State} (site : Fin words.length)
    (ready : Ready base target site.val s)
    (eval : (program base).evalInst (atSite site) s = t)
    (pc : t.pc = s.pc + 4) (memory : t.mem = s.mem) (running : t.status = s.status) :
    Prefix (program base) target s (eventsAt base [site.val] (observe s (atSite site))) t ∧
      Ready base target (site.val+1) t := by
  constructor
  · simpa [instructionTrace, eventsAt, ready.pc] using via site ready eval
  · apply ready.next _ memory running
    rw [pc, ready.pc, ip_succ]

theorem stepLoad64 {base target : Word} {s : State} (site : Fin words.length) (d b : BitVec 5)
    (off : Word) (h : Ready base target site.val s)
    (opcode : atSite site = .ldr .W64 .X64 false (g d) (.Offset (g b) off))
    (allowed : s.mem.canRead (s.readReg64 (g b) + off) 8 = true) :
    Prefix (program base) target s (eventsAt base [site.val]
      [⟨.read,s.readReg64 (g b) + off,8⟩]) (rload s d b off) ∧
      Ready base target (site.val+1) (rload s d b off) := by
  have step : (program base).evalInst (atSite site) s = rload s d b off := by
    rw [opcode]
    exact load64 _ _ _ _ _ allowed
  simpa [opcode,observe] using linear site h step rfl rfl rfl

theorem stepLoad32 {base target : Word} {s : State} (site : Fin words.length) (d b : BitVec 5)
    (off : Word) (h : Ready base target site.val s)
    (opcode : atSite site = .ldr .W32 .W32 false (g d) (.Offset (g b) off))
    (allowed : s.mem.canRead (s.readReg64 (g b) + off) 4 = true) :
    let t := rwrite s d ((s.mem.read32 (s.readReg64 (g b) + off)).setWidth 64)
    Prefix (program base) target s (eventsAt base [site.val]
      [⟨.read,s.readReg64 (g b) + off,4⟩]) t ∧ Ready base target (site.val+1) t := by
  have step : (program base).evalInst (atSite site) s =
      rwrite s d ((s.mem.read32 (s.readReg64 (g b) + off)).setWidth 64) := by
    rw [opcode]
    exact load32 _ _ _ _ _ allowed
  simpa [opcode,observe] using linear site h step rfl rfl rfl

theorem stepAddReg {base target : Word} {s : State} (site : Fin words.length) (d a b : BitVec 5)
    (h : Ready base target site.val s)
    (opcode : atSite site = .addSubShift .W64 .ADD (g d) (g a) (g b) .LSL 0) :
    let t := rwrite s d (s.readReg64 (g a) + s.readReg64 (g b))
    Prefix (program base) target s (eventsAt base [site.val] []) t ∧
      Ready base target (site.val+1) t := by
  have step : (program base).evalInst (atSite site) s =
      rwrite s d (s.readReg64 (g a) + s.readReg64 (g b)) := by
    rw [opcode]
    exact addReg _ _ _ _ _
  simpa [opcode,observe] using linear site h step rfl rfl rfl

theorem stepSubReg {base target : Word} {s : State} (site : Fin words.length) (d a b : BitVec 5)
    (h : Ready base target site.val s)
    (opcode : atSite site = .addSubShift .W64 .SUB (g d) (g a) (g b) .LSL 0) :
    let t := rwrite s d (s.readReg64 (g a) - s.readReg64 (g b))
    Prefix (program base) target s (eventsAt base [site.val] []) t ∧
      Ready base target (site.val+1) t := by
  have step : (program base).evalInst (atSite site) s =
      rwrite s d (s.readReg64 (g a) - s.readReg64 (g b)) := by
    rw [opcode]
    exact subReg _ _ _ _ _
  simpa [opcode,observe] using linear site h step rfl rfl rfl

theorem stepCmpReg {base target : Word} {s : State} (site : Fin words.length) (a b : BitVec 5)
    (h : Ready base target site.val s)
    (opcode : atSite site = .addSubShift .W64 .SUBS .xzr (g a) (g b) .LSL 0) :
    Prefix (program base) target s (eventsAt base [site.val] []) (cmpr s a b) ∧
      Ready base target (site.val+1) (cmpr s a b) := by
  have step : (program base).evalInst (atSite site) s = cmpr s a b := by
    rw [opcode]
    exact cmpRegs _ _ _ _
  simpa [opcode,observe] using linear site h step rfl rfl rfl

theorem stepCmpImm {base target : Word} {s : State} (site : Fin words.length) (r : BitVec 5)
    (imm : BitVec 12) (h : Ready base target site.val s)
    (opcode : atSite site = .addSubImm .W64 .SUBS .xzr (g r) imm false) :
    Prefix (program base) target s (eventsAt base [site.val] []) (cmpi s r (imm.zeroExtend 64)) ∧
      Ready base target (site.val+1) (cmpi s r (imm.zeroExtend 64)) := by
  have step : (program base).evalInst (atSite site) s = cmpi s r (imm.zeroExtend 64) := by
    rw [opcode]
    exact cmpImm _ _ _ _
  simpa [opcode,observe] using linear site h step rfl rfl rfl

theorem stepNE {base target : Word} {s : State} (site : Fin words.length) (jump : Nat)
    (off : Word) (h : Ready base target site.val s)
    (opcode : atSite site = .bCond .NE off)
    (delta : BitVec.ofNat 64 (4 * site.val) + off = BitVec.ofNat 64 (4 * jump)) :
    let next := if s.pstate.z then site.val+1 else jump
    let t := s.setPC (ip base next)
    Prefix (program base) target s (eventsAt base [site.val] []) t ∧ Ready base target next t := by
  have eval : (program base).evalInst (atSite site) s =
      s.setPC (ip base (if s.pstate.z then site.val+1 else jump)) := by
    rw [opcode]
    change (if !s.pstate.z then s.setPC (s.pc + off) else s.advancePC) = _
    have yes : s.pc + off = ip base jump := by
      rw [h.pc]
      simp only [ip, BitVec.add_assoc, delta]
    cases e : s.pstate.z
    · rw [if_neg (by decide : ¬ false = true)]
      simp [e, yes]
    · simp only [e, Bool.not_true, Bool.false_eq_true, if_false, if_true]
      change s.setPC (s.pc + 4) = _
      rw [h.pc, ip_succ]
  constructor
  · simpa [instructionTrace, opcode, observe, eventsAt, h.pc] using via site h eval
  · exact h.next rfl rfl rfl

theorem stepCBZ {base target : Word} {s : State} (site : Fin words.length) (jump : Nat)
    (width : RegWidth) (r : BitVec 5) (off : Word) (h : Ready base target site.val s)
    (opcode : atSite site = .cbz width false (g r) off)
    (delta : BitVec.ofNat 64 (4 * site.val) + off = BitVec.ofNat 64 (4 * jump)) :
    let zero := s.readReg width (g r) = 0
    let next := if zero then jump else site.val+1
    let t := s.setPC (ip base next)
    Prefix (program base) target s (eventsAt base [site.val] []) t ∧ Ready base target next t := by
  have eval : (program base).evalInst (atSite site) s =
      s.setPC (ip base (if s.readReg width (g r) = 0 then jump else site.val+1)) := by
    rw [opcode]
    have yes : s.pc + off = ip base jump := by
      rw [h.pc]
      simp only [ip, BitVec.add_assoc, delta]
    have no : s.pc + 4 = ip base (site.val+1) := by rw [h.pc, ip_succ]
    change (if (s.readReg width (g r) == 0) then s.setPC (s.pc + off)
      else s.advancePC) = _
    by_cases z : s.readReg width (g r) = 0
    · rw [if_pos z, beq_iff_eq.mpr z]
      simp [yes]
    · have nz : (s.readReg width (g r) == 0) = false := by
        simp only [beq_eq_false_iff_ne]
        exact z
      rw [if_neg z,nz]
      change s.setPC (s.pc + 4) = _
      rw [no]
  constructor
  · simpa [instructionTrace,opcode,observe,eventsAt,h.pc] using via site h eval
  · exact h.next rfl rfl rfl

theorem stepJump {base target : Word} {s : State} (site : Fin words.length) (jump : Nat)
    (off : Word) (h : Ready base target site.val s)
    (opcode : atSite site = .b off)
    (delta : BitVec.ofNat 64 (4 * site.val) + off = BitVec.ofNat 64 (4 * jump)) :
    let t := s.setPC (ip base jump)
    Prefix (program base) target s (eventsAt base [site.val] []) t ∧ Ready base target jump t := by
  have eval : (program base).evalInst (atSite site) s = s.setPC (ip base jump) := by
    rw [opcode]
    change s.setPC (s.pc + off) = _
    rw [h.pc]
    simp only [ip, BitVec.add_assoc, delta]
  constructor
  · simpa [instructionTrace,opcode,observe,eventsAt,h.pc] using via site h eval
  · exact h.next rfl rfl rfl

theorem stepMove {base target : Word} {s : State} (site : Fin words.length)
    (r : BitVec 5) (value : BitVec 16) (h : Ready base target site.val s)
    (opcode : atSite site = .moveWide .W64 .MOVZ (g r) value 0) :
    let t := rwrite s r (value.zeroExtend 64)
    Prefix (program base) target s (eventsAt base [site.val] []) t ∧
      Ready base target (site.val+1) t := by
  have eval : (program base).evalInst (atSite site) s = rwrite s r (value.zeroExtend 64) := by
    rw [opcode]
    simp [Program.evalInst,execInstWithSvc,execMoveWide,State.writeReg,rwrite]
  simpa [opcode,observe] using linear site h eval rfl rfl rfl

theorem stepRet {base target : Word} {s : State} (site : Fin words.length)
    (h : Ready base target site.val s) (opcode : atSite site = .ret (g 30))
    (link : s.readReg64 (g 30) = target) :
    Prefix (program base) target s (eventsAt base [site.val] []) (s.setPC target) := by
  have eval : (program base).evalInst (atSite site) s = s.setPC target := by
    rw [opcode]
    change s.setPC (s.readReg64 (g 30)) = _
    rw [link]
  simpa [instructionTrace,opcode,observe,eventsAt,h.pc] using via site h eval

theorem execShortReturn {base target : Word} {s : State}
    (h : Ready base target 57 s) (link : s.readReg64 (g 30) = target) :
    let t := (rwrite s 0 1).setPC target
    Fetched (program base) target s (eventsAt base [57,58] []) t := by
  obtain ⟨a,ha⟩ := stepMove ⟨57,by decide⟩ 0 1 h rfl
  have l : (rwrite s 0 1).readReg64 (g 30) = target := by
    simpa [rwrite,State.readReg64,State.readReg,State.advancePC,State.setPC,
      State.writeReg64, State.writeReg, RegFile.read, RegFile.write, g] using link
  have b := stepRet ⟨58,by decide⟩ ha rfl l
  have done := (a.append b).finish (by rfl)
  simpa [eventsAt_append] using done

end Quic.ConnFindODCID.ARM64
