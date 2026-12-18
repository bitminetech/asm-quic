import Proofs.QuicCertExtsX86Read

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


theorem different (a b : Address) (f : Flags) :
    Cc.ne.eval (Flags.sub .q a b f) = decide (a ≠ b) := by
  have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,mask]
  bv_omega

theorem sameWord (a b : Address) (f : Flags) :
    Cc.e.eval (Flags.sub .q a b f) = decide (a = b) := by
  have h := different a b f
  change (!Cc.e.eval (Flags.sub .q a b f)) = _ at h
  cases e : Cc.e.eval (Flags.sub .q a b f) <;> simp [e] at h <;> simp [h]

def wrapperTagLog (b : Buffers) : List Event :=
  [⟨b.entry + 128,4,[]⟩,
   ⟨b.entry + 132,6,[]⟩]

theorem wrapperTagScope (e : Loaded load a) :
    Scoped os.profile a.b (wrapperTagLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 128) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 132) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem wrapperTag (e : Loaded load a) {i n : Nat} {tag first last : Nat}
    (c : Ready a s 128 i n) (vals : Values s tag first last)
    (cond : Prop) [Decidable cond] (check : ((BitVec.ofNat 64 tag) ≠ (48#64)) ↔ cond) :
    ∃ t, Runs a (wrapperTagLog a.b) s t ∧ Ready a t (if cond then 864 else 138) i n ∧
      Kept s t ∧ bytes t.mem = bytes s.mem ∧ Values t tag first last := by
  have h := c.active
  have p := h.atPC
  let u32 := op4883f930 s
  have r31 := site31 e p
  have p32 : At a u32 132 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site32 e p32
  have flag : Cc.ne.eval u32.flags = decide cond := by
    unfold u32 op4883f930
    dsimp only
    rw [different,vals.tagWord]
    exact decide_eq_decide.mpr check
  let dest := a.b.entry + BitVec.ofNat 64 (if cond then 864 else 138)
  let z := {u32 with rip := dest}
  have jump : op0f85d6020000 u32 = z := by
    unfold op0f85d6020000 z dest
    rw [flag,p32.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 132#64 + 6 + 726 = a.b.entry + BitVec.ofNat 64 864 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 864 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r31.append q
  simp only [observe,p.pc,p32.pc,List.cons_append,List.nil_append] at path
  have kept : Kept s z := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨z,path,kept.ready c (kept.live h ⟨rfl,p.live,p.frame⟩ h.stack h.bank),kept,rfl,vals.tagWord,vals.firstWord,vals.lastWord⟩

def wrapperStopLog (b : Buffers) : List Event :=
  [⟨b.entry + 138,3,[]⟩,
   ⟨b.entry + 141,6,[]⟩]

theorem wrapperStopScope (e : Loaded load a) :
    Scoped os.profile a.b (wrapperStopLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 138) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 141) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem wrapperStop (e : Loaded load a) {i n : Nat} {tag first last : Nat}
    (c : Ready a s 138 i n) (vals : Values s tag first last)
    (cond : Prop) [Decidable cond] (check : ((BitVec.ofNat 64 last) ≠ (BitVec.ofNat 64 (a.b.start+a.input.size))) ↔ cond) :
    ∃ t, Runs a (wrapperStopLog a.b) s t ∧ Ready a t (if cond then 864 else 147) i n ∧
      Kept s t ∧ bytes t.mem = bytes s.mem ∧ Values t tag first last := by
  have h := c.active
  have p := h.atPC
  let u34 := op4d39e1 s
  have r33 := site33 e p
  have p34 : At a u34 141 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site34 e p34
  have flag : Cc.ne.eval u34.flags = decide cond := by
    unfold u34 op4d39e1
    dsimp only
    rw [different,vals.lastWord,c.stop]
    exact decide_eq_decide.mpr check
  let dest := a.b.entry + BitVec.ofNat 64 (if cond then 864 else 147)
  let z := {u34 with rip := dest}
  have jump : op0f85cd020000 u34 = z := by
    unfold op0f85cd020000 z dest
    rw [flag,p34.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 141#64 + 6 + 717 = a.b.entry + BitVec.ofNat 64 864 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 864 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r33.append q
  simp only [observe,p.pc,p34.pc,List.cons_append,List.nil_append] at path
  have kept : Kept s z := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨z,path,kept.ready c (kept.live h ⟨rfl,p.live,p.frame⟩ h.stack h.bank),kept,rfl,vals.tagWord,vals.firstWord,vals.lastWord⟩

def loopEndLog (b : Buffers) : List Event :=
  [⟨b.entry + 150,3,[]⟩,
   ⟨b.entry + 153,6,[]⟩]

theorem loopEndScope (e : Loaded load a) :
    Scoped os.profile a.b (loopEndLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 150) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 153) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem loopEnd (e : Loaded load a) {i n : Nat}
    (c : Ready a s 150 i n)
    (cond : Prop) [Decidable cond] (check : ((BitVec.ofNat 64 i) = (BitVec.ofNat 64 (a.b.start+a.input.size))) ↔ cond) :
    ∃ t, Runs a (loopEndLog a.b) s t ∧ Ready a t (if cond then 842 else 159) i n ∧
      Kept s t ∧ bytes t.mem = bytes s.mem := by
  have h := c.active
  have p := h.atPC
  let u37 := op4c39e5 s
  have r36 := site36 e p
  have p37 : At a u37 153 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site37 e p37
  have flag : Cc.e.eval u37.flags = decide cond := by
    unfold u37 op4c39e5
    dsimp only
    rw [sameWord,c.pos,c.stop]
    exact decide_eq_decide.mpr check
  let dest := a.b.entry + BitVec.ofNat 64 (if cond then 842 else 159)
  let z := {u37 with rip := dest}
  have jump : op0f84ab020000 u37 = z := by
    unfold op0f84ab020000 z dest
    rw [flag,p37.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 153#64 + 6 + 683 = a.b.entry + BitVec.ofNat 64 842 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 842 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r36.append q
  simp only [observe,p.pc,p37.pc,List.cons_append,List.nil_append] at path
  have kept : Kept s z := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨z,path,kept.ready c (kept.live h ⟨rfl,p.live,p.frame⟩ h.stack h.bank),kept,rfl⟩


end Quic.CertExts.X86_64
