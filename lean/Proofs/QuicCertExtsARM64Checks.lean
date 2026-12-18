import Proofs.QuicCertExtsARM64Read

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


theorem different (a b : Address) :
    ConditionHolds .NE (AddWithCarry64 a (~~~b) true).2 = decide (a ≠ b) := by
  have sub : (AddWithCarry64 a (~~~b) true).1 = a - b := by
    simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
    ac_rfl
  change (!((AddWithCarry64 a (~~~b) true).1 == 0)) = _
  rw [sub]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

theorem sameWord (a b : Address) :
    ConditionHolds .EQ (AddWithCarry64 a (~~~b) true).2 = decide (a = b) := by
  have h := different a b
  change (!ConditionHolds .EQ (AddWithCarry64 a (~~~b) true).2) = _ at h
  cases e : ConditionHolds .EQ (AddWithCarry64 a (~~~b) true).2 <;> simp [e] at h <;> simp [h]

def wrapperTagLog (b : Buffers) : List Event :=
  [⟨b.entry + 104,4,[]⟩,
   ⟨b.entry + 108,4,[]⟩]

theorem wrapperTagScope (e : Loaded load a) :
    Scoped os.profile a.b (wrapperTagLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 104) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 108) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem wrapperTag (e : Loaded load a) {i n : Nat} {tag first last : Nat}
    (c : Ready a s 104 i n) (vals : Values s tag first last)
    (cond : Prop) [Decidable cond] (check : ((BitVec.ofNat 64 tag) ≠ (48#64)) ↔ cond) :
    ∃ t, Runs a (wrapperTagLog a.b) s t ∧ Ready a t (if cond then 728 else 112) i n ∧
      Kept s t ∧ bytes t.mem = bytes s.mem ∧ Values t tag first last := by
  have h := c.active
  have p := h.atPC
  let u27 := opf100c07f s
  have r26 := site26 e p
  have p27 : At a u27 108 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site27 e p27
  have flag : ConditionHolds .NE u27.pstate = decide cond := by
    unfold u27 opf100c07f
    dsimp only
    rw [different,vals.tagWord]
    exact decide_eq_decide.mpr check
  let dest := a.b.entry + BitVec.ofNat 64 (if cond then 728 else 112)
  let z := {u27 with pc := dest}
  have jump : op54001361 u27 = z := by
    unfold op54001361 z dest
    rw [flag,p27.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r26.append q
  have kept : Kept s z := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨z,path,kept.ready c (kept.live h ⟨rfl,p.live,p.frame⟩ h.stack h.bank),kept,rfl,vals.tagWord,vals.firstWord,vals.lastWord⟩

def wrapperStopLog (b : Buffers) : List Event :=
  [⟨b.entry + 112,4,[]⟩,
   ⟨b.entry + 116,4,[]⟩]

theorem wrapperStopScope (e : Loaded load a) :
    Scoped os.profile a.b (wrapperStopLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 112) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 116) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem wrapperStop (e : Loaded load a) {i n : Nat} {tag first last : Nat}
    (c : Ready a s 112 i n) (vals : Values s tag first last)
    (cond : Prop) [Decidable cond] (check : ((BitVec.ofNat 64 last) ≠ (BitVec.ofNat 64 (a.b.start+a.input.size))) ↔ cond) :
    ∃ t, Runs a (wrapperStopLog a.b) s t ∧ Ready a t (if cond then 728 else 120) i n ∧
      Kept s t ∧ bytes t.mem = bytes s.mem ∧ Values t tag first last := by
  have h := c.active
  have p := h.atPC
  let u29 := opeb1500bf s
  have r28 := site28 e p
  have p29 : At a u29 116 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site29 e p29
  have flag : ConditionHolds .NE u29.pstate = decide cond := by
    unfold u29 opeb1500bf
    dsimp only
    rw [different,vals.lastWord,c.stop]
    exact decide_eq_decide.mpr check
  let dest := a.b.entry + BitVec.ofNat 64 (if cond then 728 else 120)
  let z := {u29 with pc := dest}
  have jump : op54001321 u29 = z := by
    unfold op54001321 z dest
    rw [flag,p29.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r28.append q
  have kept : Kept s z := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨z,path,kept.ready c (kept.live h ⟨rfl,p.live,p.frame⟩ h.stack h.bank),kept,rfl,vals.tagWord,vals.firstWord,vals.lastWord⟩

def loopEndLog (b : Buffers) : List Event :=
  [⟨b.entry + 124,4,[]⟩,
   ⟨b.entry + 128,4,[]⟩]

theorem loopEndScope (e : Loaded load a) :
    Scoped os.profile a.b (loopEndLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 124) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 128) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem loopEnd (e : Loaded load a) {i n : Nat}
    (c : Ready a s 124 i n)
    (cond : Prop) [Decidable cond] (check : ((BitVec.ofNat 64 i) = (BitVec.ofNat 64 (a.b.start+a.input.size))) ↔ cond) :
    ∃ t, Runs a (loopEndLog a.b) s t ∧ Ready a t (if cond then 712 else 132) i n ∧
      Kept s t ∧ bytes t.mem = bytes s.mem := by
  have h := c.active
  have p := h.atPC
  let u32 := opeb15029f s
  have r31 := site31 e p
  have p32 : At a u32 128 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site32 e p32
  have flag : ConditionHolds .EQ u32.pstate = decide cond := by
    unfold u32 opeb15029f
    dsimp only
    rw [sameWord,c.pos,c.stop]
    exact decide_eq_decide.mpr check
  let dest := a.b.entry + BitVec.ofNat 64 (if cond then 712 else 132)
  let z := {u32 with pc := dest}
  have jump : op54001240 u32 = z := by
    unfold op54001240 z dest
    rw [flag,p32.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r31.append q
  have kept : Kept s z := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨z,path,kept.ready c (kept.live h ⟨rfl,p.live,p.frame⟩ h.stack h.bank),kept,rfl⟩


end Quic.CertExts.ARM64
