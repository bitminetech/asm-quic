import Proofs.QuicCertExtsARM64Checks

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


def itemTagLog (b : Buffers) : List Event :=
  [⟨b.entry + 176,4,[]⟩,
   ⟨b.entry + 180,4,[]⟩]

theorem itemTagScope (e : Loaded load a) :
    Scoped os.profile a.b (itemTagLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 176) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 180) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem itemTag (e : Loaded load a) {i n : Nat} {tag first last : Nat}
    (c : Ready a s 176 i n) (vals : Values s tag first last)
    (cond : Prop) [Decidable cond] (check : ((BitVec.ofNat 64 tag) ≠ (48#64)) ↔ cond) :
    ∃ t, Runs a (itemTagLog a.b) s t ∧ Ready a t (if cond then 728 else 184) i n ∧
      Kept s t ∧ bytes t.mem = bytes s.mem ∧ Values t tag first last := by
  have h := c.active
  have p := h.atPC
  let u45 := opf100c07f s
  have r44 := site44 e p
  have p45 : At a u45 180 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site45 e p45
  have flag : ConditionHolds .NE u45.pstate = decide cond := by
    unfold u45 opf100c07f
    dsimp only
    rw [different,vals.tagWord]
    exact decide_eq_decide.mpr check
  let dest := a.b.entry + BitVec.ofNat 64 (if cond then 728 else 184)
  let z := {u45 with pc := dest}
  have jump : op54001121 u45 = z := by
    unfold op54001121 z dest
    rw [flag,p45.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r44.append q
  have kept : Kept s z := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨z,path,kept.ready c (kept.live h ⟨rfl,p.live,p.frame⟩ h.stack h.bank),kept,rfl,vals.tagWord,vals.firstWord,vals.lastWord⟩

def oidTagLog (b : Buffers) : List Event :=
  [⟨b.entry + 236,4,[]⟩,
   ⟨b.entry + 240,4,[]⟩]

theorem oidTagScope (e : Loaded load a) :
    Scoped os.profile a.b (oidTagLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 236) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 240) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem oidTag (e : Loaded load a) {i n : Nat} {tag first last : Nat}
    (c : Ready a s 236 i n) (vals : Values s tag first last)
    (cond : Prop) [Decidable cond] (check : ((BitVec.ofNat 64 tag) ≠ (6#64)) ↔ cond) :
    ∃ t, Runs a (oidTagLog a.b) s t ∧ Ready a t (if cond then 728 else 244) i n ∧
      Kept s t ∧ bytes t.mem = bytes s.mem ∧ Values t tag first last := by
  have h := c.active
  have p := h.atPC
  let u60 := opf100187f s
  have r59 := site59 e p
  have p60 : At a u60 240 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site60 e p60
  have flag : ConditionHolds .NE u60.pstate = decide cond := by
    unfold u60 opf100187f
    dsimp only
    rw [different,vals.tagWord]
    exact decide_eq_decide.mpr check
  let dest := a.b.entry + BitVec.ofNat 64 (if cond then 728 else 244)
  let z := {u60 with pc := dest}
  have jump : op54000f41 u60 = z := by
    unfold op54000f41 z dest
    rw [flag,p60.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r59.append q
  have kept : Kept s z := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨z,path,kept.ready c (kept.live h ⟨rfl,p.live,p.frame⟩ h.stack h.bank),kept,rfl,vals.tagWord,vals.firstWord,vals.lastWord⟩

def fieldTagLog (b : Buffers) : List Event :=
  [⟨b.entry + 440,4,[]⟩,
   ⟨b.entry + 444,4,[]⟩]

theorem fieldTagScope (e : Loaded load a) :
    Scoped os.profile a.b (fieldTagLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 440) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 444) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem fieldTag (e : Loaded load a) {i n : Nat} {tag first last : Nat}
    (c : Ready a s 440 i n) (vals : Values s tag first last)
    (cond : Prop) [Decidable cond] (check : ((BitVec.ofNat 64 tag) ≠ (1#64)) ↔ cond) :
    ∃ t, Runs a (fieldTagLog a.b) s t ∧ Ready a t (if cond then 524 else 448) i n ∧
      Kept s t ∧ bytes t.mem = bytes s.mem ∧ Values t tag first last := by
  have h := c.active
  have p := h.atPC
  let u111 := opf100047f s
  have r110 := site110 e p
  have p111 : At a u111 444 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site111 e p111
  have flag : ConditionHolds .NE u111.pstate = decide cond := by
    unfold u111 opf100047f
    dsimp only
    rw [different,vals.tagWord]
    exact decide_eq_decide.mpr check
  let dest := a.b.entry + BitVec.ofNat 64 (if cond then 524 else 448)
  let z := {u111 with pc := dest}
  have jump : op54000281 u111 = z := by
    unfold op54000281 z dest
    rw [flag,p111.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r110.append q
  have kept : Kept s z := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨z,path,kept.ready c (kept.live h ⟨rfl,p.live,p.frame⟩ h.stack h.bank),kept,rfl,vals.tagWord,vals.firstWord,vals.lastWord⟩

def dataTagLog (b : Buffers) : List Event :=
  [⟨b.entry + 524,4,[]⟩,
   ⟨b.entry + 528,4,[]⟩]

theorem dataTagScope (e : Loaded load a) :
    Scoped os.profile a.b (dataTagLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 524) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 528) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem dataTag (e : Loaded load a) {i n : Nat} {tag first last : Nat}
    (c : Ready a s 524 i n) (vals : Values s tag first last)
    (cond : Prop) [Decidable cond] (check : ((BitVec.ofNat 64 tag) ≠ (4#64)) ↔ cond) :
    ∃ t, Runs a (dataTagLog a.b) s t ∧ Ready a t (if cond then 728 else 532) i n ∧
      Kept s t ∧ bytes t.mem = bytes s.mem ∧ Values t tag first last := by
  have h := c.active
  have p := h.atPC
  let u132 := opf100107f s
  have r131 := site131 e p
  have p132 : At a u132 528 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site132 e p132
  have flag : ConditionHolds .NE u132.pstate = decide cond := by
    unfold u132 opf100107f
    dsimp only
    rw [different,vals.tagWord]
    exact decide_eq_decide.mpr check
  let dest := a.b.entry + BitVec.ofNat 64 (if cond then 728 else 532)
  let z := {u132 with pc := dest}
  have jump : op54000641 u132 = z := by
    unfold op54000641 z dest
    rw [flag,p132.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r131.append q
  have kept : Kept s z := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨z,path,kept.ready c (kept.live h ⟨rfl,p.live,p.frame⟩ h.stack h.bank),kept,rfl,vals.tagWord,vals.firstWord,vals.lastWord⟩

def dataStopLog (b : Buffers) : List Event :=
  [⟨b.entry + 532,4,[]⟩,
   ⟨b.entry + 536,4,[]⟩]

theorem dataStopScope (e : Loaded load a) :
    Scoped os.profile a.b (dataStopLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 532) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 536) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem dataStop (e : Loaded load a) {i n : Nat} {tag first last : Nat}
    (c : Ready a s 532 i n) (vals : Values s tag first last)
    {limit : Address} (lim : reg s 22 = limit)
    (cond : Prop) [Decidable cond] (check : ((BitVec.ofNat 64 last) ≠ limit) ↔ cond) :
    ∃ t, Runs a (dataStopLog a.b) s t ∧ Ready a t (if cond then 728 else 540) i n ∧
      Kept s t ∧ bytes t.mem = bytes s.mem ∧ Values t tag first last := by
  have h := c.active
  have p := h.atPC
  let u134 := opeb1600bf s
  have r133 := site133 e p
  have p134 : At a u134 536 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site134 e p134
  have flag : ConditionHolds .NE u134.pstate = decide cond := by
    unfold u134 opeb1600bf
    dsimp only
    rw [different,vals.lastWord,lim]
    exact decide_eq_decide.mpr check
  let dest := a.b.entry + BitVec.ofNat 64 (if cond then 728 else 540)
  let z := {u134 with pc := dest}
  have jump : op54000601 u134 = z := by
    unfold op54000601 z dest
    rw [flag,p134.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r133.append q
  have kept : Kept s z := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨z,path,kept.ready c (kept.live h ⟨rfl,p.live,p.frame⟩ h.stack h.bank),kept,rfl,vals.tagWord,vals.firstWord,vals.lastWord⟩


end Quic.CertExts.ARM64
