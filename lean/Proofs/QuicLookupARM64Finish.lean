import Proofs.QuicLookupARM64Setup

namespace Quic.Lookup.ARM64
open Arm64
open Quic.Slot (TableKind)
open Quic.Slot.Registered (Obs)
open Quic.Baseline (Region Address)
open Quic.StreamDropRx.ARM64 (MemoryFrame spAligned_of_mod)
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
variable {os : OS} {k : TableKind} (c : Call os k) {t : State} {es : List Obs}

def restore (t : State) :=
  let fp := t.writeReg64 (.gpr 29) (reg c.s 29)
  let lr := fp.writeReg64 .lr c.d.b.ret
  (lr.writeReg64 .sp (c.d.b.low + 32)).advancePC

def finish (t : State) := (restore c t).setPC c.d.b.ret
def ending (b : Buffers) : List Obs :=
  [(b.entry+44,some (b.low,16),none),(b.entry+48,none,none)]

theorem keptAfter (ran : Ran c (launch c) t es) : Kept c t := by
  unfold Kept
  rw [ran.effects.1]
  exact (spilled c).trans (MemoryFrame.word _ _ _ (fun _ hi => .inl (c.d.outputByte hi)))

theorem untouched {i j : Nat} (h : i+8 ≤ j) (max : j ≤ 16) (m : Memory) (v : Address) :
    (m.write64 (atByte c.d.b.low j) v).read64 (atByte c.d.b.low i) =
      m.read64 (atByte c.d.b.low i) := by
  let r := fun x => ∃ k : Nat, k < 8 ∧ x = atByte (atByte c.d.b.low j) k
  have f : MemoryFrame r m (m.write64 (atByte c.d.b.low j) v) :=
    MemoryFrame.word _ _ _ (fun a ha => ⟨a,ha,rfl⟩)
  apply f.read64
  rintro a ha ⟨b,hb,eq⟩
  unfold atByte at eq
  rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add] at eq
  have same : BitVec.ofNat 64 (i + a) = BitVec.ofNat 64 (j + b) := by bv_omega
  have e := congrArg BitVec.toNat same
  simp only [BitVec.toNat_ofNat] at e
  omega

theorem reloaded (ran : Ran c (launch c) t es) :
    t.mem.read64 c.d.b.low = reg c.s 29 ∧ t.mem.read64 (c.d.b.low+8) = c.d.b.ret := by
  have f : MemoryFrame c.d.b.result.Contains (launch c).mem t.mem := by
    rw [ran.effects.1]
    exact MemoryFrame.word _ _ _ (fun _ hi => c.d.outputByte hi)
  have eq (i : Nat) (hi : i+8 ≤ 16) :
      t.mem.read64 (atByte c.d.b.low i) = (saved c).read64 (atByte c.d.b.low i) := by
    rw [f.read64]
    · exact untouched c (i := i) (j := 16) hi (by decide) _ _
    · intro j hj out
      exact c.d.valid.writeSep.2.2 _ out
        (c.d.frameIn.sub (c.d.frameOffset (i := j) (j := i) (by rw [(frameSize os).1];omega)))
  have left := (eq 0 (by decide)).trans
    ((untouched c (i := 0) (j := 8) (by decide) (by decide) (c.s.mem.write64 c.d.b.low (reg c.s 29)) c.d.b.ret))
  simp only [atByte,show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] at left
  exact ⟨left.trans (Slot.ARM64.word_roundtrip _ _ _),
    (eq 8 (by decide)).trans (Slot.ARM64.word_roundtrip _ _ _)⟩

theorem exitRun (ran : Ran c (launch c) t es) :
    Route c t (ending c.d.b) (finish c t) ∧ ABI c (finish c t) := by
  obtain ⟨_,status,ret,sp,live,savedRegs⟩ := ran.effects
  change t.pc = c.d.b.entry+44 at ret
  change t.sp = c.d.b.low at sp
  have f := keptAfter c ran
  have left := f.readable _ _ (c.read (c.d.b.frame os.profile) (by simp) _ _
    (stackFit c (i := 0) (n := 8) (by decide) (by decide)))
  simp [atByte] at left
  have right := f.readable _ _ (c.read (c.d.b.frame os.profile) (by simp) _ _
    (stackFit c (i := 8) (n := 8) (by decide) (by decide)))
  change t.mem.canRead (c.d.b.low+8) 8 = true at right
  have a : Route c t [(c.d.b.entry+44,some (c.d.b.low,16),none)] (restore c t) := by
    refine tick (i := 11) (op := .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 32))
      (by cases k <;> decide) ret live f (by cases k <;> decide +kernel) ?_ ?_ ?_
      (fun _ _ h => by cases h)
    · change (t.pc,some (t.sp,16),none) = (_ : Obs)
      rw [ret,sp]
    · have align : t.spAligned = true := spAligned_of_mod t (sp.symm ▸ stackAligned c)
      change (if !t.spAligned then _ else _) = _
      rw [align]
      change (if !(t.mem.canRead t.sp 8 && t.mem.canRead (t.sp+8) 8) then _ else _) = _
      rw [sp,left,right]
      change ((((t.writeReg64 (.gpr 29) (t.mem.read64 t.sp)).writeReg64 .lr
        (t.mem.read64 (t.sp+8))).writeReg64 .sp (t.sp+32)).advancePC) = _
      rw [sp,(reloaded c ran).1,(reloaded c ran).2]
      rfl
    · intro a w h
      cases h
      simpa [atByte] using stackFit c (i := 0) (n := 16) (by decide) (by decide)
  have b : Route c (restore c t) [(c.d.b.entry+48,none,none)] (finish c t) := by
    have pc : (restore c t).pc = c.d.b.entry+48 := by
      change t.pc+4 = _;rw [ret,BitVec.add_assoc];rfl
    exact quiet (i := 12) (op := .ret .lr) (by cases k <;> decide) pc live f
      (by cases k <;> decide +kernel) rfl rfl
  refine ⟨.cons a b,live,rfl,c.sp.symm,ran.vectors,?_⟩
  intro i hi
  have same := savedRegs i (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega)
  by_cases lr : i = 30#5
  · subst i;exact c.link.symm
  by_cases fp : i = 29#5
  · subst i;rfl
  simp only [finish,restore,State.advancePC,State.writeReg64,State.setPC,RegFile.read,RegFile.write,
    lr,fp,↓reduceIte]
  simp [launch,tableArg,countArg,strideArg,spill,widthArg,stateArg,handleArg,outArg,baseArg,
    start,set,State.setPC,State.advancePC,State.writeReg64,State.setMem,RegFile.read,RegFile.write,
    lr,fp,show i ≠ 0#5 by bv_omega,show i ≠ 1#5 by bv_omega,show i ≠ 2#5 by bv_omega,
    show i ≠ 3#5 by bv_omega,show i ≠ 4#5 by bv_omega,show i ≠ 5#5 by bv_omega,
    show i ≠ 6#5 by bv_omega] at same ⊢
  exact same

theorem total (os : OS) (k : TableKind) : Total (model os k) := by
  intro arg
  let c : Call os k := arg
  obtain ⟨t,xs,h⟩ := invoke (launched c)
  obtain ⟨path,abi⟩ := exitRun c h
  have whole : Route c c.s (trace c.d.b xs) (finish c t) :=
    .append (.append (setupRun c) h.path) path
  refine ⟨finish c t,trace c.d.b xs,⟨whole.first,abi.2.1⟩,whole,⟨xs,h.nested,rfl⟩,
    ?_,abi,?_,congrArg some h.effects.2.1,?_⟩
  · have sz : limit os.profile k = 32 := by cases os <;> cases k <;> rfl
    rw [sz]
    have := h.small
    simp only [trace,List.length_append,List.length_cons,List.length_nil]
    omega
  · exact ⟨fun x a b => (keptAfter c h).outside x (fun bad => bad.elim a b),(keptAfter c h).perm⟩
  · intro i hi
    change some (t.mem.read8 (atByte c.d.b.output i)) = some (((c.d.v.answer) >>> (8*i)).setWidth 8)
    rw [(launched c).agrees.answer]
    exact congrArg some (h.bytes.1 i hi)

theorem equal (os : OS) (k : TableKind) : Quic.Baseline.Equal (requirements (model os k)) :=
  baseline _ (Slot.ARM64.equal os) (total os k)

end Quic.Lookup.ARM64
