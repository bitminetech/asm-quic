import Proofs.QuicCertExtsARM64Search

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



structure Selected (a : Invocation os) (s : State) (pc : Nat) (d : Target) (j old len : Nat) : Prop where
  search : Searching a s pc d j
  offset : reg s 10 = BitVec.ofNat 64 old
  lengthWord : reg s 11 = BitVec.ofNat 64 len

structure Comparing (a : Invocation os) (s : State) (pc : Nat) (d : Target) (j old k : Nat) : Prop where
  search : Searching a s pc d j
  left : reg s 10 = inputAt a.b old
  right : reg s 11 = inputAt a.b d.pos
  index : reg s 12 = BitVec.ofNat 64 k

structure Compared (a : Invocation os) (s : State) (pc : Nat) (d : Target) (j old k : Nat)
    (x y : UInt8) : Prop where
  cmp : Comparing a s pc d j old k
  xWord : reg s 13 = x.toBitVec.setWidth 64
  yWord : reg s 14 = y.toBitVec.setWidth 64

variable {d : Target} {j old len k : Nat} {x y : UInt8}

theorem octetNe (x y : UInt8) :
    (x.toBitVec.setWidth 64 ≠ y.toBitVec.setWidth 64) ↔ x ≠ y := by
  refine not_congr ⟨fun h => ?_,fun h => by rw [h]⟩
  apply UInt8.toNat_inj.mp
  have xlt := x.toBitVec.isLt
  have ylt := y.toBitVec.isLt
  change x.toBitVec.toNat = y.toBitVec.toNat
  have eq := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth] at eq
  omega

def rowEndLog (b : Buffers) : List Event :=
  [⟨b.entry + 320,4,[]⟩,
   ⟨b.entry + 324,4,[]⟩]

theorem rowEndScope (e : Loaded load a) :
    Scoped os.profile a.b (rowEndLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 320) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 324) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem rowEnd (e : Loaded load a) (c : Searching a s 320 d j)
    (lt : j ≤ d.count) (cap : d.count ≤ 292) :
    ∃ t, Runs a (rowEndLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Searching a t (if j = d.count then 392 else 328) d j := by
  have r := c
  have look := r.lookup
  have key := look.key
  have b0 := key.measured.ready
  have h := b0.active
  have flagEq : decide ((rowAt os.profile a.b j) = (rowAt os.profile a.b d.count)) = decide (j = d.count) := by
    exact decide_eq_decide.mpr (rowEq os.profile a.b lt cap)
  have p := h.atPC
  let u81 := opeb18013f s
  have r80 := site80 e p
  have p81 : At a u81 324 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site81 e p81
  have flag : ConditionHolds .EQ u81.pstate = decide (j = d.count) := by
    unfold u81 opeb18013f
    dsimp only
    rw [sameWord,r.index,b0.table]
    exact flagEq
  let dest := a.b.entry + BitVec.ofNat 64 (if j = d.count then 392 else 328)
  let u := {u81 with pc := dest}
  have jump : op54000220 u81 = u := by
    unfold op54000220 u dest
    rw [flag,p81.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r80.append q
  have live : Live a u (if j = d.count then 392 else 328) := ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  have search : Searching a u (if j = d.count then 392 else 328) d j :=
    ⟨⟨⟨⟨⟨live,key.measured.ready.base,key.measured.ready.pos,key.measured.ready.stop,key.measured.ready.table⟩,key.measured.limit,key.measured.first,key.measured.widthWord⟩,key.packedWord⟩⟩,r.index⟩
  exact ⟨u,path,rfl,search⟩

def skipLengthLog (b : Buffers) : List Event :=
  [⟨b.entry + 340,4,[]⟩,
   ⟨b.entry + 344,4,[]⟩]

theorem skipLengthScope (e : Loaded load a) :
    Scoped os.profile a.b (skipLengthLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 340) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 344) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem skipLength (e : Loaded load a) (c : Selected a s 340 d j old len)
    (small : len ≤ 2048) (limit : d.width ≤ 2048) :
    ∃ t, Runs a (skipLengthLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Selected a t (if len ≠ d.width then 320 else 348) d j old len := by
  have r := c.search
  have look := r.lookup
  have key := look.key
  have b0 := key.measured.ready
  have h := b0.active
  have flagEq : decide ((BitVec.ofNat 64 len) ≠ (BitVec.ofNat 64 d.width)) = decide (len ≠ d.width) := by
    exact decide_eq_decide.mpr (not_congr (natWord (by omega) (by omega)))
  have p := h.atPC
  let u86 := opeb1a017f s
  have r85 := site85 e p
  have p86 : At a u86 344 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site86 e p86
  have flag : ConditionHolds .NE u86.pstate = decide (len ≠ d.width) := by
    unfold u86 opeb1a017f
    dsimp only
    rw [different,c.lengthWord,key.measured.widthWord]
    exact flagEq
  let dest := a.b.entry + BitVec.ofNat 64 (if len ≠ d.width then 320 else 348)
  let u := {u86 with pc := dest}
  have jump : op54ffff41 u86 = u := by
    unfold op54ffff41 u dest
    rw [flag,p86.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r85.append q
  have live : Live a u (if len ≠ d.width then 320 else 348) := ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  have search : Searching a u (if len ≠ d.width then 320 else 348) d j :=
    ⟨⟨⟨⟨⟨live,key.measured.ready.base,key.measured.ready.pos,key.measured.ready.stop,key.measured.ready.table⟩,key.measured.limit,key.measured.first,key.measured.widthWord⟩,key.packedWord⟩⟩,r.index⟩
  exact ⟨u,path,rfl,⟨search,c.offset,c.lengthWord⟩⟩

def unequalLog (b : Buffers) : List Event :=
  [⟨b.entry + 368,4,[]⟩,
   ⟨b.entry + 372,4,[]⟩]

theorem unequalScope (e : Loaded load a) :
    Scoped os.profile a.b (unequalLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 368) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 372) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem unequal (e : Loaded load a) (c : Compared a s 368 d j old k x y) :
    ∃ t, Runs a (unequalLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Compared a t (if x ≠ y then 320 else 376) d j old k x y := by
  have r := c.cmp.search
  have look := r.lookup
  have key := look.key
  have b0 := key.measured.ready
  have h := b0.active
  have flagEq : decide ((x.toBitVec.setWidth 64) ≠ (y.toBitVec.setWidth 64)) = decide (x ≠ y) := by
    exact decide_eq_decide.mpr (octetNe x y)
  have p := h.atPC
  let u93 := opeb0e01bf s
  have r92 := site92 e p
  have p93 : At a u93 372 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site93 e p93
  have flag : ConditionHolds .NE u93.pstate = decide (x ≠ y) := by
    unfold u93 opeb0e01bf
    dsimp only
    rw [different,c.xWord,c.yWord]
    exact flagEq
  let dest := a.b.entry + BitVec.ofNat 64 (if x ≠ y then 320 else 376)
  let u := {u93 with pc := dest}
  have jump : op54fffe61 u93 = u := by
    unfold op54fffe61 u dest
    rw [flag,p93.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r92.append q
  have live : Live a u (if x ≠ y then 320 else 376) := ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  have search : Searching a u (if x ≠ y then 320 else 376) d j :=
    ⟨⟨⟨⟨⟨live,key.measured.ready.base,key.measured.ready.pos,key.measured.ready.stop,key.measured.ready.table⟩,key.measured.limit,key.measured.first,key.measured.widthWord⟩,key.packedWord⟩⟩,r.index⟩
  exact ⟨u,path,rfl,⟨⟨search,c.cmp.left,c.cmp.right,c.cmp.index⟩,c.xWord,c.yWord⟩⟩

def moreBytesLog (b : Buffers) : List Event :=
  [⟨b.entry + 380,4,[]⟩,
   ⟨b.entry + 384,4,[]⟩]

theorem moreBytesScope (e : Loaded load a) :
    Scoped os.profile a.b (moreBytesLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 380) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 384) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem moreBytes (e : Loaded load a) (c : Comparing a s 380 d j old k)
    (small : k ≤ d.width) (limit : d.width ≤ 2048) :
    ∃ t, Runs a (moreBytesLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Comparing a t (if k < d.width then 360 else 388) d j old k := by
  have r := c.search
  have look := r.lookup
  have key := look.key
  have b0 := key.measured.ready
  have h := b0.active
  have flagEq : decide ((BitVec.ofNat 64 k).toNat < (BitVec.ofNat 64 d.width).toNat) = decide (k < d.width) := by
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : k < 2^64),
      Nat.mod_eq_of_lt (by omega : d.width < 2^64)]
  have p := h.atPC
  let u96 := opeb1a019f s
  have r95 := site95 e p
  have p96 : At a u96 384 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site96 e p96
  have flag : ConditionHolds .CC u96.pstate = decide (k < d.width) := by
    unfold u96 opeb1a019f
    dsimp only
    rw [lessWord,c.index,key.measured.widthWord]
    exact flagEq
  let dest := a.b.entry + BitVec.ofNat 64 (if k < d.width then 360 else 388)
  let u := {u96 with pc := dest}
  have jump : op54ffff43 u96 = u := by
    unfold op54ffff43 u dest
    rw [flag,p96.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r95.append q
  have live : Live a u (if k < d.width then 360 else 388) := ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  have search : Searching a u (if k < d.width then 360 else 388) d j :=
    ⟨⟨⟨⟨⟨live,key.measured.ready.base,key.measured.ready.pos,key.measured.ready.stop,key.measured.ready.table⟩,key.measured.limit,key.measured.first,key.measured.widthWord⟩,key.packedWord⟩⟩,r.index⟩
  exact ⟨u,path,rfl,⟨search,c.left,c.right,c.index⟩⟩

end Quic.CertExts.ARM64
