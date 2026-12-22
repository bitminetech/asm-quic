import Proofs.QuicExpandLabelARM64Local
import Proofs.QuicMessageHashARM64Data
import Expected.QuicExpandLabelARM64Outer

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

structure Transfer (s : State) (src dst : Address) (n : Nat) : Prop where
  count : n ≤ 64
  srcEnd : src.toNat + n ≤ 2^64
  dstEnd : dst.toNat + n ≤ 2^64
  apart : ∀ p, within dst n p → ¬ within src n p
  away : ∀ p, within dst n p → ¬ protectedAt s p
  read : Readable s.mem src n
  write : ∀ i k, i+k ≤ n → s.mem.canWrite (offset dst i) k = true

structure Held (s t : State) : Prop where
  r19 : reg t 19 = reg s 19
  r20 : reg t 20 = reg s 20
  r21 : reg t 21 = reg s 21
  r22 : reg t 22 = reg s 22
  r23 : reg t 23 = reg s 23
  r24 : reg t 24 = reg s 24
  r25 : reg t 25 = reg s 25
  r26 : reg t 26 = reg s 26

structure Copied (s t : State) (src dst : Address) (n : Nat) : Prop where
  saved : Held s t
  keep : Retained s.mem t.mem
  cells : ∀ p, ¬ within dst n p → t.mem.cells p = s.mem.cells p
  data : ∀ i < n, t.mem.read8 (atByte dst i) = s.mem.read8 (atByte src i)

structure Moving (base : Address) (s start t : State) (src dst : Address) (n pc i : Nat) : Prop where
  atSite : At base s t (4*pc)
  source : reg t 1 = atByte src i
  dest : reg t 0 = atByte dst i
  left : reg t 2 = BitVec.ofNat 64 (n-i)
  saved : Held start t
  keep : Retained start.mem t.mem
  cells : ∀ p, ¬ within dst n p → t.mem.cells p = start.mem.cells p
  part : ∀ j < i, t.mem.read8 (atByte dst j) = start.mem.read8 (atByte src j)

theorem extend (g : Transfer s src dst n) (h : Moving base s start t src dst n pc i)
    (fit : i+k ≤ n) (grant : Retained t.mem m)
    (frame : ∀ p, (∀ j < k, p ≠ atByte (atByte dst i) j) → m.cells p = t.mem.cells p)
    (value : ∀ j < k, m.read8 (atByte (atByte dst i) j) = t.mem.read8 (atByte (atByte src i) j)) :
    Stable s m ∧ Retained start.mem m ∧
      (∀ p, ¬ within dst n p → m.cells p = start.mem.cells p) ∧
      ∀ j < i+k, m.read8 (atByte dst j) = start.mem.read8 (atByte src j) := by
  have outside (p : Address) (off : ¬ within dst n p) : m.cells p = t.mem.cells p := by
    apply frame
    intro j hj eq
    rw [plus] at eq
    exact off (eq.symm ▸ inside g.dstEnd (show i+j < n by omega))
  refine ⟨⟨h.atSite.fixed.keep.trans grant,?_⟩,h.keep.trans grant,
    fun p off => (outside p off).trans (h.cells p off),?_⟩
  · intro p hp
    exact (outside p (fun hit => g.away p hit hp)).trans (h.atSite.fixed.frame p hp)
  intro j hj
  by_cases early : j < i
  · rw [← h.part j early]
    have eq : m.cells (atByte dst j) = t.mem.cells (atByte dst j) := by
      apply frame
      intro r hr
      rw [plus]
      have := g.dstEnd
      have hn := g.count
      change offset dst j ≠ offset dst (i+r)
      rw [Ne,← BitVec.toNat_inj,offsetNat dst j (by omega),offsetNat dst (i+r) (by omega)]
      omega
    simp only [Memory.read8,eq]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt early)
  have out : ¬ within dst n (atByte src (i+r)) :=
    fun hit => g.apart _ hit (inside g.srcEnd (by omega))
  rw [← plus dst,value r (by omega),plus]
  simp only [Memory.read8,h.cells _ out]

theorem compareCC (a b : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 a (~~~b) true).2 = decide (a.toNat < b.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change (!sum.msb) = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega


theorem at52 (w : Bool) (site : pc = 52 ∨ pc = 77 ∨ pc = 122) :
    Arm64.decode (words w)[pc+0]! = some (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 560)) := by
  rcases site with rfl|rfl|rfl
  · exact dec52 w
  · exact dec77 w
  · exact dec122 w

theorem at53 (w : Bool) (site : pc = 52 ∨ pc = 77 ∨ pc = 122) :
    Arm64.decode (words w)[pc+1]! = some (.addSubImm .W64 .SUBS .xzr (.gpr 2) 8 false) := by
  rcases site with rfl|rfl|rfl
  · exact dec53 w
  · exact dec78 w
  · exact dec123 w

theorem at54 (w : Bool) (site : pc = 52 ∨ pc = 77 ∨ pc = 122) :
    Arm64.decode (words w)[pc+2]! = some (.bCond .CC 20) := by
  rcases site with rfl|rfl|rfl
  · exact dec54 w
  · exact dec79 w
  · exact dec124 w

theorem at55 (w : Bool) (site : pc = 52 ∨ pc = 77 ∨ pc = 122) :
    Arm64.decode (words w)[pc+3]! = some (.ldr .W64 .X64 false (.gpr 3) (.PostIndex (.gpr 1) 8)) := by
  rcases site with rfl|rfl|rfl
  · exact dec55 w
  · exact dec80 w
  · exact dec125 w

theorem at56 (w : Bool) (site : pc = 52 ∨ pc = 77 ∨ pc = 122) :
    Arm64.decode (words w)[pc+4]! = some (.str .X64 (.gpr 3) (.PostIndex (.gpr 0) 8)) := by
  rcases site with rfl|rfl|rfl
  · exact dec56 w
  · exact dec81 w
  · exact dec126 w

theorem at57 (w : Bool) (site : pc = 52 ∨ pc = 77 ∨ pc = 122) :
    Arm64.decode (words w)[pc+5]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 8 false) := by
  rcases site with rfl|rfl|rfl
  · exact dec57 w
  · exact dec82 w
  · exact dec127 w

theorem at58 (w : Bool) (site : pc = 52 ∨ pc = 77 ∨ pc = 122) :
    Arm64.decode (words w)[pc+6]! = some (.b (-20)) := by
  rcases site with rfl|rfl|rfl
  · exact dec58 w
  · exact dec83 w
  · exact dec128 w

theorem at59 (w : Bool) (site : pc = 52 ∨ pc = 77 ∨ pc = 122) :
    Arm64.decode (words w)[pc+7]! = some (.cbz .W64 false (.gpr 2) 20) := by
  rcases site with rfl|rfl|rfl
  · exact dec59 w
  · exact dec84 w
  · exact dec129 w

theorem at60 (w : Bool) (site : pc = 52 ∨ pc = 77 ∨ pc = 122) :
    Arm64.decode (words w)[pc+8]! = some (.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 1) 1)) := by
  rcases site with rfl|rfl|rfl
  · exact dec60 w
  · exact dec85 w
  · exact dec130 w

theorem at61 (w : Bool) (site : pc = 52 ∨ pc = 77 ∨ pc = 122) :
    Arm64.decode (words w)[pc+9]! = some (.str .B8 (.gpr 3) (.PostIndex (.gpr 0) 1)) := by
  rcases site with rfl|rfl|rfl
  · exact dec61 w
  · exact dec86 w
  · exact dec131 w

theorem at62 (w : Bool) (site : pc = 52 ∨ pc = 77 ∨ pc = 122) :
    Arm64.decode (words w)[pc+10]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 1 false) := by
  rcases site with rfl|rfl|rfl
  · exact dec62 w
  · exact dec87 w
  · exact dec132 w

theorem at63 (w : Bool) (site : pc = 52 ∨ pc = 77 ∨ pc = 122) :
    Arm64.decode (words w)[pc+11]! = some (.b (-16)) := by
  rcases site with rfl|rfl|rfl
  · exact dec63 w
  · exact dec88 w
  · exact dec133 w

theorem stepPC {i : Nat} (eq : t.pc = atByte base (4*i)) :
    t.pc+4 = atByte base (4*(i+1)) := by
  rw [eq,show 4*(i+1) = 4*i+4 by omega,← plus];rfl

end Quic.ExpandLabel.ARM64
