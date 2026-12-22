import Proofs.QuicExpandLabelARM64Move

namespace Quic.ExpandLabel.ARM64
open Quic.HkdfExtract
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src dst : Address} {l : Memory}

variable {pc : Nat} {start : State}

def plain (base : Address) (pc : Nat) : Event := ⟨atByte base (4*pc),4,[]⟩
def testWordLog (base : Address) (pc : Nat) := [plain base (pc+1),plain base (pc+2)]
def testByteLog (base : Address) (pc : Nat) := [plain base (pc+7)]

theorem testWord (e : Entry os base s) (site : pc = 52 ∨ pc = 77 ∨ pc = 122) (count : n ≤ 64)
    (h : Moving base s start t src dst n (pc+1) i) :
    ∃ u, Path (win os) base t (testWordLog base pc) u ∧
      Moving base s start u src dst n (pc + if n-i < 8 then 7 else 3) i := by
  have r := h.atSite
  have code := r.fixed.code e
  have p := one (s:=t) (k:=pc+1) code (by omega) r.pc r.live (at53 (win os) site) (op53_eq _ _)
  let v := op53 t
  have pc2 : v.pc = atByte base (4*(pc+2)) := stepPC r.pc
  have q := one (s:=v) (k:=pc+2) code (by omega) pc2 r.live (at54 (win os) site) (op54_eq _ _)
  have branch : ConditionHolds .CC v.pstate = decide (n-i < 8) := by
    change ConditionHolds .CC (AddWithCarry64 (reg t 2) (~~~8#64) true).2 = _
    rw [compareCC,h.left,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  let out := {v with pc := atByte base (4*(pc + if n-i < 8 then 7 else 3))}
  have next : op54 v = out := by
    unfold op54 out
    rw [branch,pc2]
    by_cases fit : n-i < 8
    · rw [decide_eq_true fit,if_pos fit,if_pos rfl,show 4*(pc+7) = 4*(pc+2)+20 by omega,← plus];rfl
    · rw [decide_eq_false fit,if_neg fit,if_neg (by decide),show 4*(pc+3) = 4*(pc+2)+4 by omega,← plus];rfl
  have path : Path (win os) base t (testWordLog base pc) (op54 v) := by
    rcases site with rfl|rfl|rfl <;> exact p.trans q
  rw [next] at path
  exact ⟨out,path,⟨rfl,r.live,r.sp,r.fixed⟩,
    h.source,h.dest,h.left,⟨h.saved.r19,h.saved.r20,h.saved.r21,h.saved.r22,h.saved.r23,h.saved.r24,h.saved.r25,h.saved.r26⟩,h.keep,h.cells,h.part⟩

theorem testByte (e : Entry os base s) (site : pc = 52 ∨ pc = 77 ∨ pc = 122) (count : n ≤ 64)
    (h : Moving base s start t src dst n (pc+7) i) :
    ∃ u, Path (win os) base t (testByteLog base pc) u ∧
      Moving base s start u src dst n (pc + if n-i = 0 then 12 else 8) i := by
  have r := h.atSite
  have p := one (s:=t) (k:=pc+7) (r.fixed.code e) (by omega) r.pc r.live (at59 (win os) site) (op59_eq _ _)
  have zero : (reg t 2 == 0) = decide (n-i = 0) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,h.left,← BitVec.toNat_inj,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  let out := {t with pc := atByte base (4*(pc + if n-i = 0 then 12 else 8))}
  have next : op59 t = out := by
    unfold op59 out
    rw [zero,r.pc]
    by_cases fit : n-i = 0
    · rw [decide_eq_true fit,if_pos fit,if_pos rfl,show 4*(pc+12) = 4*(pc+7)+20 by omega,← plus];rfl
    · rw [decide_eq_false fit,if_neg fit,if_neg (by decide),show 4*(pc+8) = 4*(pc+7)+4 by omega,← plus];rfl
  have path : Path (win os) base t (testByteLog base pc) (op59 t) := by
    rcases site with rfl|rfl|rfl <;> exact p
  rw [next] at path
  exact ⟨out,path,⟨rfl,r.live,r.sp,r.fixed⟩,
    h.source,h.dest,h.left,⟨h.saved.r19,h.saved.r20,h.saved.r21,h.saved.r22,h.saved.r23,h.saved.r24,h.saved.r25,h.saved.r26⟩,h.keep,h.cells,h.part⟩


def pieceWordLog (base src dst : Address) (pc i : Nat) : List Event :=
  [⟨atByte base (4*(pc+3)),4,[(.read,atByte src i,8)]⟩,
   ⟨atByte base (4*(pc+4)),4,[(.write,atByte dst i,8)]⟩,plain base (pc+5),plain base (pc+6)]

theorem pieceWord (e : Entry os base s) (site : pc = 52 ∨ pc = 77 ∨ pc = 122)
    (g : Transfer s src dst n)
    (h : Moving base s start t src dst n (pc+3) i) (fit : i+8 ≤ n) :
    ∃ u, Path (win os) base t (pieceWordLog base src dst pc i) u ∧
      Moving base s start u src dst n (pc+1) (i+8) := by
  have r := h.atSite
  have read : t.mem.canRead (reg t 1) 8 = true := by
    rw [h.source];exact r.fixed.keep.readable _ _ (g.read i _ fit)
  have write : t.mem.canWrite (reg t 0) 8 = true := by
    rw [h.dest];exact (writable r.fixed.keep _ _).trans (g.write i _ fit)
  have code := r.fixed.code e
  have p := one (s:=t) (k:=pc+3) code (by omega) r.pc r.live (at55 (win os) site) (op55_eq _ _ read)
  let v := op55 t
  have pc1 : v.pc = atByte base (4*(pc+4)) := stepPC r.pc
  have p1 := one (s:=v) (k:=pc+4) code (by omega) pc1 r.live (at56 (win os) site) (op56_eq _ _ write)
  let w := op56 v
  have pc2 : w.pc = atByte base (4*(pc+5)) := stepPC pc1
  have mem : w.mem = t.mem.write64 (atByte dst i) (t.mem.read64 (atByte src i)) := by
    change t.mem.write64 (reg t 0) (((t.mem.read64 (reg t 1)).setWidth 64).setWidth 64) = _
    rw [h.dest,h.source]
    simp
  have grant : Retained t.mem w.mem := by rw [mem];exact store64 (keep _)
  have frame : ∀ p, (∀ j < 8, p ≠ atByte (atByte dst i) j) → w.mem.cells p = t.mem.cells p := by
    intro p off
    rw [mem]
    exact write64_outside _ _ _ _ off
  have value : ∀ j < 8, w.mem.read8 (atByte (atByte dst i) j) = t.mem.read8 (atByte (atByte src i) j) := by
    intro j hj
    rw [mem]
    unfold atByte
    rw [← Quic.MessageHash.ARM64.extractRead _ _ _ hj,word_roundtrip,
      Quic.MessageHash.ARM64.extractRead _ _ _ hj]
  obtain ⟨ready,kept,away,part⟩ := extend g h fit grant frame value
  have code2 := ready.code e
  have p2 := one (s:=w) (k:=pc+5) code2 (by omega) pc2 r.live (at57 (win os) site) (op57_eq _ _)
  let z := op57 w
  have pc3 : z.pc = atByte base (4*(pc+6)) := stepPC pc2
  have p3 := one (s:=z) (k:=pc+6) code2 (by omega) pc3 r.live (at58 (win os) site) (op58_eq _ _)
  have path : Path (win os) base t (pieceWordLog base src dst pc i) (op58 z) := by
    unfold pieceWordLog
    rw [← h.source,← h.dest]
    rcases site with rfl|rfl|rfl <;> exact p.trans (p1.trans (p2.trans p3))
  refine ⟨op58 z,path,⟨?_,r.live,r.sp,ready⟩,?_,?_,?_,
    ⟨h.saved.r19,h.saved.r20,h.saved.r21,h.saved.r22,h.saved.r23,h.saved.r24,h.saved.r25,h.saved.r26⟩,
    kept,away,part⟩
  · change z.pc+(-20) = _
    rw [pc3,show 4*(pc+6) = 4*(pc+1)+20 by omega,← plus]
    unfold atByte;bv_omega
  · change reg t 1+8 = _
    rw [h.source];exact plus _ _ 8
  · change reg t 0+8 = _
    rw [h.dest];exact plus _ _ 8
  · change reg t 2-8 = _
    rw [h.left,show n-i = n-(i+8)+8 by omega,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ (BitVec.ofNat 64 8)

def pieceByteLog (base src dst : Address) (pc i : Nat) : List Event :=
  [⟨atByte base (4*(pc+8)),4,[(.read,atByte src i,1)]⟩,
   ⟨atByte base (4*(pc+9)),4,[(.write,atByte dst i,1)]⟩,plain base (pc+10),plain base (pc+11)]

theorem pieceByte (e : Entry os base s) (site : pc = 52 ∨ pc = 77 ∨ pc = 122)
    (g : Transfer s src dst n)
    (h : Moving base s start t src dst n (pc+8) i) (fit : i+1 ≤ n) :
    ∃ u, Path (win os) base t (pieceByteLog base src dst pc i) u ∧
      Moving base s start u src dst n (pc+7) (i+1) := by
  have r := h.atSite
  have read : t.mem.canRead (reg t 1) 1 = true := by
    rw [h.source];exact r.fixed.keep.readable _ _ (g.read i _ fit)
  have write : t.mem.canWrite (reg t 0) 1 = true := by
    rw [h.dest];exact (writable r.fixed.keep _ _).trans (g.write i _ fit)
  have code := r.fixed.code e
  have p := one (s:=t) (k:=pc+8) code (by omega) r.pc r.live (at60 (win os) site) (op60_eq _ _ read)
  let v := op60 t
  have pc1 : v.pc = atByte base (4*(pc+9)) := stepPC r.pc
  have p1 := one (s:=v) (k:=pc+9) code (by omega) pc1 r.live (at61 (win os) site) (op61_eq _ _ write)
  let w := op61 v
  have pc2 : w.pc = atByte base (4*(pc+10)) := stepPC pc1
  have mem : w.mem = t.mem.write8 (atByte dst i) (t.mem.read8 (atByte src i)) := by
    change t.mem.write8 (reg t 0) (((t.mem.read8 (reg t 1)).setWidth 64).setWidth 8) = _
    rw [h.dest,h.source]
    simp
  have grant : Retained t.mem w.mem := by rw [mem];exact store8 (keep _)
  have frame : ∀ p, (∀ j < 1, p ≠ atByte (atByte dst i) j) → w.mem.cells p = t.mem.cells p := by
    intro p off
    rw [mem]
    have ne : p ≠ atByte dst i := by simpa [atByte] using off 0 (by decide)
    simp [Memory.write8,ne]
  have value : ∀ j < 1, w.mem.read8 (atByte (atByte dst i) j) = t.mem.read8 (atByte (atByte src i) j) := by
    intro j hj
    rw [mem]
    have : j = 0 := by omega
    subst j
    simp [atByte,Memory.read8,Memory.write8]
  obtain ⟨ready,kept,away,part⟩ := extend g h fit grant frame value
  have code2 := ready.code e
  have p2 := one (s:=w) (k:=pc+10) code2 (by omega) pc2 r.live (at62 (win os) site) (op62_eq _ _)
  let z := op62 w
  have pc3 : z.pc = atByte base (4*(pc+11)) := stepPC pc2
  have p3 := one (s:=z) (k:=pc+11) code2 (by omega) pc3 r.live (at63 (win os) site) (op63_eq _ _)
  have path : Path (win os) base t (pieceByteLog base src dst pc i) (op63 z) := by
    unfold pieceByteLog
    rw [← h.source,← h.dest]
    rcases site with rfl|rfl|rfl <;> exact p.trans (p1.trans (p2.trans p3))
  refine ⟨op63 z,path,⟨?_,r.live,r.sp,ready⟩,?_,?_,?_,
    ⟨h.saved.r19,h.saved.r20,h.saved.r21,h.saved.r22,h.saved.r23,h.saved.r24,h.saved.r25,h.saved.r26⟩,
    kept,away,part⟩
  · change z.pc+(-16) = _
    rw [pc3,show 4*(pc+11) = 4*(pc+7)+16 by omega,← plus]
    unfold atByte;bv_omega
  · change reg t 1+1 = _
    rw [h.source];exact plus _ _ 1
  · change reg t 0+1 = _
    rw [h.dest];exact plus _ _ 1
  · change reg t 2-1 = _
    rw [h.left,show n-i = n-(i+1)+1 by omega,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ (BitVec.ofNat 64 1)

end Quic.ExpandLabel.ARM64
