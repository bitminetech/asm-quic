import Proofs.QuicCertExtsX86Search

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



structure Selected (a : Invocation os) (s : Cpu) (pc : Nat) (d : Target) (j old len : Nat) : Prop where
  search : Searching a s pc d j
  offset : s.regs.rcx = BitVec.ofNat 64 old
  lengthWord : s.regs.rdx = BitVec.ofNat 64 len

structure Comparing (a : Invocation os) (s : Cpu) (pc : Nat) (d : Target) (j old k : Nat) : Prop where
  search : Searching a s pc d j
  left : s.regs.rcx = inputAt a.b old
  right : s.regs.rdx = inputAt a.b d.pos
  index : s.regs.rsi = BitVec.ofNat 64 k

structure Compared (a : Invocation os) (s : Cpu) (pc : Nat) (d : Target) (j old k : Nat)
    (x y : UInt8) : Prop where
  cmp : Comparing a s pc d j old k
  xWord : s.regs.r10 = x.toBitVec.setWidth 64
  yWord : s.regs.r11 = y.toBitVec.setWidth 64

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
  [⟨b.entry + 410,3,[]⟩,
   ⟨b.entry + 413,2,[]⟩]

theorem rowEndScope (e : Loaded load a) :
    Scoped os.profile a.b (rowEndLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 410) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 413) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem rowEnd (e : Loaded load a) (c : Searching a s 410 d j)
    (lt : j ≤ d.count) (cap : d.count ≤ 292) :
    ∃ t, Runs a (rowEndLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Searching a t (if j = d.count then 470 else 415) d j := by
  have r := c
  have look := r.lookup
  have key := look.key
  have b0 := key.measured.ready
  have h := b0.active
  have flagEq : decide ((rowAt os.profile a.b j) = (rowAt os.profile a.b d.count)) = decide (j = d.count) := by
    exact decide_eq_decide.mpr (rowEq os.profile a.b lt cap)
  have p := h.atPC
  let u98 := op4c39f8 s
  have r97 := site97 e p
  have p98 : At a u98 413 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site98 e p98
  have flag : Cc.e.eval u98.flags = decide (j = d.count) := by
    unfold u98 op4c39f8
    dsimp only
    rw [sameWord,r.index,b0.table]
    exact flagEq
  let dest := a.b.entry + BitVec.ofNat 64 (if j = d.count then 470 else 415)
  let u := {u98 with rip := dest}
  have jump : op7437 u98 = u := by
    unfold op7437 u dest
    rw [flag,p98.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 413#64 + 2 + 55 = a.b.entry + BitVec.ofNat 64 470 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 470 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r97.append q
  simp only [observe,p.pc,p98.pc,List.cons_append,List.nil_append] at path
  have live : Live a u (if j = d.count then 470 else 415) := ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.ambient,h.out⟩
  have search : Searching a u (if j = d.count then 470 else 415) d j :=
    ⟨⟨⟨⟨⟨live,key.measured.ready.base,key.measured.ready.pos,key.measured.ready.stop,key.measured.ready.table⟩,key.measured.limit,key.measured.first,key.measured.widthWord⟩,key.packedWord⟩,look.firstReg,look.sizeReg⟩,r.index⟩
  exact ⟨u,path,rfl,search⟩

def skipLengthLog (b : Buffers) : List Event :=
  [⟨b.entry + 428,3,[]⟩,
   ⟨b.entry + 431,2,[]⟩]

theorem skipLengthScope (e : Loaded load a) :
    Scoped os.profile a.b (skipLengthLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 428) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 431) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem skipLength (e : Loaded load a) (c : Selected a s 428 d j old len)
    (small : len ≤ 2048) (limit : d.width ≤ 2048) :
    ∃ t, Runs a (skipLengthLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Selected a t (if len ≠ d.width then 410 else 433) d j old len := by
  have r := c.search
  have look := r.lookup
  have key := look.key
  have b0 := key.measured.ready
  have h := b0.active
  have flagEq : decide ((BitVec.ofNat 64 len) ≠ (BitVec.ofNat 64 d.width)) = decide (len ≠ d.width) := by
    exact decide_eq_decide.mpr (not_congr (natWord (by omega) (by omega)))
  have p := h.atPC
  let u103 := op4c39ca s
  have r102 := site102 e p
  have p103 : At a u103 431 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site103 e p103
  have flag : Cc.ne.eval u103.flags = decide (len ≠ d.width) := by
    unfold u103 op4c39ca
    dsimp only
    rw [different,c.lengthWord,look.sizeReg]
    exact flagEq
  let dest := a.b.entry + BitVec.ofNat 64 (if len ≠ d.width then 410 else 433)
  let u := {u103 with rip := dest}
  have jump : op75e9 u103 = u := by
    unfold op75e9 u dest
    rw [flag,p103.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 431#64 + 2 + (-23) = a.b.entry + BitVec.ofNat 64 410 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 410 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r102.append q
  simp only [observe,p.pc,p103.pc,List.cons_append,List.nil_append] at path
  have live : Live a u (if len ≠ d.width then 410 else 433) := ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.ambient,h.out⟩
  have search : Searching a u (if len ≠ d.width then 410 else 433) d j :=
    ⟨⟨⟨⟨⟨live,key.measured.ready.base,key.measured.ready.pos,key.measured.ready.stop,key.measured.ready.table⟩,key.measured.limit,key.measured.first,key.measured.widthWord⟩,key.packedWord⟩,look.firstReg,look.sizeReg⟩,r.index⟩
  exact ⟨u,path,rfl,⟨search,c.offset,c.lengthWord⟩⟩

def unequalLog (b : Buffers) : List Event :=
  [⟨b.entry + 452,3,[]⟩,
   ⟨b.entry + 455,2,[]⟩]

theorem unequalScope (e : Loaded load a) :
    Scoped os.profile a.b (unequalLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 452) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 455) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem unequal (e : Loaded load a) (c : Compared a s 452 d j old k x y) :
    ∃ t, Runs a (unequalLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Compared a t (if x ≠ y then 410 else 457) d j old k x y := by
  have r := c.cmp.search
  have look := r.lookup
  have key := look.key
  have b0 := key.measured.ready
  have h := b0.active
  have flagEq : decide ((y.toBitVec.setWidth 64) ≠ (x.toBitVec.setWidth 64)) = decide (x ≠ y) := by
    exact decide_eq_decide.mpr (Iff.trans (octetNe y x) ne_comm)
  have p := h.atPC
  let u110 := op4d39d3 s
  have r109 := site109 e p
  have p110 : At a u110 455 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site110 e p110
  have flag : Cc.ne.eval u110.flags = decide (x ≠ y) := by
    unfold u110 op4d39d3
    dsimp only
    rw [different,c.yWord,c.xWord]
    exact flagEq
  let dest := a.b.entry + BitVec.ofNat 64 (if x ≠ y then 410 else 457)
  let u := {u110 with rip := dest}
  have jump : op75d1 u110 = u := by
    unfold op75d1 u dest
    rw [flag,p110.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 455#64 + 2 + (-47) = a.b.entry + BitVec.ofNat 64 410 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 410 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r109.append q
  simp only [observe,p.pc,p110.pc,List.cons_append,List.nil_append] at path
  have live : Live a u (if x ≠ y then 410 else 457) := ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.ambient,h.out⟩
  have search : Searching a u (if x ≠ y then 410 else 457) d j :=
    ⟨⟨⟨⟨⟨live,key.measured.ready.base,key.measured.ready.pos,key.measured.ready.stop,key.measured.ready.table⟩,key.measured.limit,key.measured.first,key.measured.widthWord⟩,key.packedWord⟩,look.firstReg,look.sizeReg⟩,r.index⟩
  exact ⟨u,path,rfl,⟨⟨search,c.cmp.left,c.cmp.right,c.cmp.index⟩,c.xWord,c.yWord⟩⟩

def moreBytesLog (b : Buffers) : List Event :=
  [⟨b.entry + 460,3,[]⟩,
   ⟨b.entry + 463,2,[]⟩]

theorem moreBytesScope (e : Loaded load a) :
    Scoped os.profile a.b (moreBytesLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 460) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 463) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem moreBytes (e : Loaded load a) (c : Comparing a s 460 d j old k)
    (small : k ≤ d.width) (limit : d.width ≤ 2048) :
    ∃ t, Runs a (moreBytesLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Comparing a t (if k < d.width then 442 else 465) d j old k := by
  have r := c.search
  have look := r.lookup
  have key := look.key
  have b0 := key.measured.ready
  have h := b0.active
  have flagEq : decide ((BitVec.ofNat 64 k).toNat < (BitVec.ofNat 64 d.width).toNat) = decide (k < d.width) := by
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : k < 2^64),
      Nat.mod_eq_of_lt (by omega : d.width < 2^64)]
  have p := h.atPC
  let u113 := op4c39ce s
  have r112 := site112 e p
  have p113 : At a u113 463 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site113 e p113
  have flag : Cc.b.eval u113.flags = decide (k < d.width) := by
    unfold u113 op4c39ce
    dsimp only
    rw [lessWord,c.index,look.sizeReg]
    exact flagEq
  let dest := a.b.entry + BitVec.ofNat 64 (if k < d.width then 442 else 465)
  let u := {u113 with rip := dest}
  have jump : op72e9 u113 = u := by
    unfold op72e9 u dest
    rw [flag,p113.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 463#64 + 2 + (-23) = a.b.entry + BitVec.ofNat 64 442 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 442 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r112.append q
  simp only [observe,p.pc,p113.pc,List.cons_append,List.nil_append] at path
  have live : Live a u (if k < d.width then 442 else 465) := ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.ambient,h.out⟩
  have search : Searching a u (if k < d.width then 442 else 465) d j :=
    ⟨⟨⟨⟨⟨live,key.measured.ready.base,key.measured.ready.pos,key.measured.ready.stop,key.measured.ready.table⟩,key.measured.limit,key.measured.first,key.measured.widthWord⟩,key.packedWord⟩,look.firstReg,look.sizeReg⟩,r.index⟩
  exact ⟨u,path,rfl,⟨search,c.left,c.right,c.index⟩⟩

end Quic.CertExts.X86_64
