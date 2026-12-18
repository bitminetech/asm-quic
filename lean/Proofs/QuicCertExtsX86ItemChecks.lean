import Proofs.QuicCertExtsX86Checks

namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


def itemTagLog (b : Buffers) : List Event :=
  [⟨b.entry + 223,4,[]⟩,
   ⟨b.entry + 227,6,[]⟩]

theorem itemTagScope (e : Loaded load a) :
    Scoped os.profile a.b (itemTagLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 223) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 227) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem itemTag (e : Loaded load a) {i n : Nat} {tag first last : Nat}
    (c : Ready a s 223 i n) (vals : Values s tag first last)
    (cond : Prop) [Decidable cond] (check : ((BitVec.ofNat 64 tag) ≠ (48#64)) ↔ cond) :
    ∃ t, Runs a (itemTagLog a.b) s t ∧ Ready a t (if cond then 864 else 233) i n ∧
      Kept s t ∧ bytes t.mem = bytes s.mem ∧ Values t tag first last := by
  have h := c.active
  have p := h.atPC
  let u54 := op4883f930 s
  have r53 := site53 e p
  have p54 : At a u54 227 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site54 e p54
  have flag : Cc.ne.eval u54.flags = decide cond := by
    unfold u54 op4883f930
    dsimp only
    rw [different,vals.tagWord]
    exact decide_eq_decide.mpr check
  let dest := a.b.entry + BitVec.ofNat 64 (if cond then 864 else 233)
  let z := {u54 with rip := dest}
  have jump : op0f8577020000 u54 = z := by
    unfold op0f8577020000 z dest
    rw [flag,p54.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 227#64 + 6 + 631 = a.b.entry + BitVec.ofNat 64 864 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 864 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r53.append q
  simp only [observe,p.pc,p54.pc,List.cons_append,List.nil_append] at path
  have kept : Kept s z := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨z,path,kept.ready c (kept.live h ⟨rfl,p.live,p.frame⟩ h.stack h.bank),kept,rfl,vals.tagWord,vals.firstWord,vals.lastWord⟩

def oidTagLog (b : Buffers) : List Event :=
  [⟨b.entry + 303,4,[]⟩,
   ⟨b.entry + 307,6,[]⟩]

theorem oidTagScope (e : Loaded load a) :
    Scoped os.profile a.b (oidTagLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 303) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 307) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem oidTag (e : Loaded load a) {i n : Nat} {tag first last : Nat}
    (c : Ready a s 303 i n) (vals : Values s tag first last)
    (cond : Prop) [Decidable cond] (check : ((BitVec.ofNat 64 tag) ≠ (6#64)) ↔ cond) :
    ∃ t, Runs a (oidTagLog a.b) s t ∧ Ready a t (if cond then 864 else 313) i n ∧
      Kept s t ∧ bytes t.mem = bytes s.mem ∧ Values t tag first last := by
  have h := c.active
  have p := h.atPC
  let u73 := op4883f906 s
  have r72 := site72 e p
  have p73 : At a u73 307 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site73 e p73
  have flag : Cc.ne.eval u73.flags = decide cond := by
    unfold u73 op4883f906
    dsimp only
    rw [different,vals.tagWord]
    exact decide_eq_decide.mpr check
  let dest := a.b.entry + BitVec.ofNat 64 (if cond then 864 else 313)
  let z := {u73 with rip := dest}
  have jump : op0f8527020000 u73 = z := by
    unfold op0f8527020000 z dest
    rw [flag,p73.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 307#64 + 6 + 551 = a.b.entry + BitVec.ofNat 64 864 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 864 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r72.append q
  simp only [observe,p.pc,p73.pc,List.cons_append,List.nil_append] at path
  have kept : Kept s z := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨z,path,kept.ready c (kept.live h ⟨rfl,p.live,p.frame⟩ h.stack h.bank),kept,rfl,vals.tagWord,vals.firstWord,vals.lastWord⟩

def fieldTagLog (b : Buffers) : List Event :=
  [⟨b.entry + 543,4,[]⟩,
   ⟨b.entry + 547,2,[]⟩]

theorem fieldTagScope (e : Loaded load a) :
    Scoped os.profile a.b (fieldTagLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 543) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 547) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem fieldTag (e : Loaded load a) {i n : Nat} {tag first last : Nat}
    (c : Ready a s 543 i n) (vals : Values s tag first last)
    (cond : Prop) [Decidable cond] (check : ((BitVec.ofNat 64 tag) ≠ (1#64)) ↔ cond) :
    ∃ t, Runs a (fieldTagLog a.b) s t ∧ Ready a t (if cond then 652 else 549) i n ∧
      Kept s t ∧ bytes t.mem = bytes s.mem ∧ Values t tag first last := by
  have h := c.active
  have p := h.atPC
  let u132 := op4883f901 s
  have r131 := site131 e p
  have p132 : At a u132 547 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site132 e p132
  have flag : Cc.ne.eval u132.flags = decide cond := by
    unfold u132 op4883f901
    dsimp only
    rw [different,vals.tagWord]
    exact decide_eq_decide.mpr check
  let dest := a.b.entry + BitVec.ofNat 64 (if cond then 652 else 549)
  let z := {u132 with rip := dest}
  have jump : op7567 u132 = z := by
    unfold op7567 z dest
    rw [flag,p132.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 547#64 + 2 + 103 = a.b.entry + BitVec.ofNat 64 652 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 652 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r131.append q
  simp only [observe,p.pc,p132.pc,List.cons_append,List.nil_append] at path
  have kept : Kept s z := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨z,path,kept.ready c (kept.live h ⟨rfl,p.live,p.frame⟩ h.stack h.bank),kept,rfl,vals.tagWord,vals.firstWord,vals.lastWord⟩

def dataTagLog (b : Buffers) : List Event :=
  [⟨b.entry + 652,4,[]⟩,
   ⟨b.entry + 656,6,[]⟩]

theorem dataTagScope (e : Loaded load a) :
    Scoped os.profile a.b (dataTagLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 652) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 656) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem dataTag (e : Loaded load a) {i n : Nat} {tag first last : Nat}
    (c : Ready a s 652 i n) (vals : Values s tag first last)
    (cond : Prop) [Decidable cond] (check : ((BitVec.ofNat 64 tag) ≠ (4#64)) ↔ cond) :
    ∃ t, Runs a (dataTagLog a.b) s t ∧ Ready a t (if cond then 864 else 662) i n ∧
      Kept s t ∧ bytes t.mem = bytes s.mem ∧ Values t tag first last := by
  have h := c.active
  have p := h.atPC
  let u157 := op4883f904 s
  have r156 := site156 e p
  have p157 : At a u157 656 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site157 e p157
  have flag : Cc.ne.eval u157.flags = decide cond := by
    unfold u157 op4883f904
    dsimp only
    rw [different,vals.tagWord]
    exact decide_eq_decide.mpr check
  let dest := a.b.entry + BitVec.ofNat 64 (if cond then 864 else 662)
  let z := {u157 with rip := dest}
  have jump : op0f85ca000000 u157 = z := by
    unfold op0f85ca000000 z dest
    rw [flag,p157.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 656#64 + 6 + 202 = a.b.entry + BitVec.ofNat 64 864 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 864 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r156.append q
  simp only [observe,p.pc,p157.pc,List.cons_append,List.nil_append] at path
  have kept : Kept s z := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨z,path,kept.ready c (kept.live h ⟨rfl,p.live,p.frame⟩ h.stack h.bank),kept,rfl,vals.tagWord,vals.firstWord,vals.lastWord⟩

def dataStopLog (b : Buffers) : List Event :=
  [⟨b.entry + 662,3,[]⟩,
   ⟨b.entry + 665,6,[]⟩]

theorem dataStopScope (e : Loaded load a) :
    Scoped os.profile a.b (dataStopLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 662) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 665) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem dataStop (e : Loaded load a) {i n : Nat} {tag first last : Nat}
    (c : Ready a s 662 i n) (vals : Values s tag first last)
    {limit : Address} (lim : s.regs.r13 = limit)
    (cond : Prop) [Decidable cond] (check : ((BitVec.ofNat 64 last) ≠ limit) ↔ cond) :
    ∃ t, Runs a (dataStopLog a.b) s t ∧ Ready a t (if cond then 864 else 671) i n ∧
      Kept s t ∧ bytes t.mem = bytes s.mem ∧ Values t tag first last := by
  have h := c.active
  have p := h.atPC
  let u159 := op4d39e9 s
  have r158 := site158 e p
  have p159 : At a u159 665 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site159 e p159
  have flag : Cc.ne.eval u159.flags = decide cond := by
    unfold u159 op4d39e9
    dsimp only
    rw [different,vals.lastWord,lim]
    exact decide_eq_decide.mpr check
  let dest := a.b.entry + BitVec.ofNat 64 (if cond then 864 else 671)
  let z := {u159 with rip := dest}
  have jump : op0f85c1000000 u159 = z := by
    unfold op0f85c1000000 z dest
    rw [flag,p159.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 665#64 + 6 + 193 = a.b.entry + BitVec.ofNat 64 864 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 864 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r158.append q
  simp only [observe,p.pc,p159.pc,List.cons_append,List.nil_append] at path
  have kept : Kept s z := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨z,path,kept.ready c (kept.live h ⟨rfl,p.live,p.frame⟩ h.stack h.bank),kept,rfl,vals.tagWord,vals.firstWord,vals.lastWord⟩


end Quic.CertExts.X86_64
