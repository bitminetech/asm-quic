import Proofs.QuicHkdfExtractARM64Zero
import Proofs.QuicMessageHashARM64Data
import Expected.QuicHkdfExtractARM64Outer

namespace Quic.HkdfExtract.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


theorem Outer.trans {w : Bool} {xs ys} (p : Outer w base s xs t) (q : Outer w base t ys u) :
    Outer w base s (xs ++ ys) u := by
  induction p with
  | done => exact q
  | cons h _ ih => exact .cons h (ih q)

structure Armed (base : Address) (s t : State) (src : Address) (k pc : Nat) : Prop where
  atSite : At base s t (4*pc)
  source : reg t 1 = src
  dest : reg t 0 = spot s k
  amount : t.mem.read64 (spot s 1184) = 32

structure Ready (base : Address) (s t u : State) (src : Address) (k other pc : Nat) : Prop where
  atSite : At base s u (4*pc)
  headers : Headers s u.mem
  filled : Filled s.mem.read8 u.mem.read8 src (spot s k)
  keeps : ∀ i < 32, u.mem.read8 (atByte (spot s other) i) = t.mem.read8 (atByte (spot s other) i)

variable {pc : Nat}

def both (s : State) (k : Nat) (src : Address) := ((spot s k ||| src) &&& 7#64 == 0)

structure Moving (base : Address) (s t u : State) (src : Address) (k pc i : Nat) : Prop where
  atSite : At base s u (4*pc)
  source : reg u 1 = atByte src i
  dest : reg u 0 = atByte (spot s k) i
  left : reg u 2 = BitVec.ofNat 64 (32-i)
  frame : Changed s k 32 t.mem u.mem
  part : ∀ q < i, u.mem.read8 (atByte (spot s k) q) = s.mem.read8 (atByte src q)

theorem appendWord (e : Entry os base s) (h : Moving base s t u src k pc i)
    (g : Source (bottom s) 1200 src) (ne : src ≠ 0)
    (hi : k+32 ≤ 928) (fit : i+8 ≤ 32) :
    let out := u.mem.write64 (reg u 0) (u.mem.read64 (reg u 1))
    Local s out ∧ Changed s k 32 t.mem out ∧
    ∀ q < i+8, out.read8 (atByte (spot s k) q) = s.mem.read8 (atByte src q) := by
  have dst : reg u 0 = spot s (k+i) := h.dest.trans (plus _ _ _)
  dsimp only
  rw [dst,h.source]
  have d := stored (i:=k+i) e u.mem (u.mem.read64 (atByte src i)) (by omega)
  refine ⟨h.atSite.fixed.next e d (by omega) (by omega) (by omega),⟨h.frame.keep.trans d.keep,?_⟩,?_⟩
  · intro p out
    rw [d.cells,h.frame.cells _ out]
    unfold spot at *
    rw [within,e.stack.index (by omega)]
    rw [within,e.stack.index (by omega)] at out
    omega
  intro q limit
  by_cases earlier : q < i
  · rw [← h.part _ earlier]
    unfold spot
    rw [plus]
    exact d.delta.kept e.stack (by omega) (by omega) (by omega)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt earlier)
  have hr : r < 8 := by omega
  rw [← h.atSite.fixed.source e g ne (show i+r < 32 by omega),← plus (spot s k),← plus src]
  rw [show atByte (spot s k) i = spot s (k+i) from plus _ _ _]
  unfold atByte
  rw [← Quic.MessageHash.ARM64.extractRead _ _ _ hr,word_roundtrip,
      Quic.MessageHash.ARM64.extractRead _ _ _ hr]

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

theorem at52 (w : Bool) (site : pc = 52 ∨ pc = 78) :
    Arm64.decode (words w)[pc+0]! = some (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 368)) := by
  rcases site with rfl|rfl
  · exact dec52 w
  · exact dec78 w

theorem at53 (w : Bool) (site : pc = 52 ∨ pc = 78) :
    Arm64.decode (words w)[pc+1]! = some (.addSubImm .W64 .SUBS .xzr (.gpr 2) 8 false) := by
  rcases site with rfl|rfl
  · exact dec53 w
  · exact dec79 w

theorem at54 (w : Bool) (site : pc = 52 ∨ pc = 78) :
    Arm64.decode (words w)[pc+2]! = some (.bCond .CC 20) := by
  rcases site with rfl|rfl
  · exact dec54 w
  · exact dec80 w

theorem at55 (w : Bool) (site : pc = 52 ∨ pc = 78) :
    Arm64.decode (words w)[pc+3]! = some (.ldr .W64 .X64 false (.gpr 3) (.PostIndex (.gpr 1) 8)) := by
  rcases site with rfl|rfl
  · exact dec55 w
  · exact dec81 w

theorem at56 (w : Bool) (site : pc = 52 ∨ pc = 78) :
    Arm64.decode (words w)[pc+4]! = some (.str .X64 (.gpr 3) (.PostIndex (.gpr 0) 8)) := by
  rcases site with rfl|rfl
  · exact dec56 w
  · exact dec82 w

theorem at57 (w : Bool) (site : pc = 52 ∨ pc = 78) :
    Arm64.decode (words w)[pc+5]! = some (.addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 8 false) := by
  rcases site with rfl|rfl
  · exact dec57 w
  · exact dec83 w

theorem at58 (w : Bool) (site : pc = 52 ∨ pc = 78) :
    Arm64.decode (words w)[pc+6]! = some (.b (-20)) := by
  rcases site with rfl|rfl
  · exact dec58 w
  · exact dec84 w

theorem at59 (w : Bool) (site : pc = 52 ∨ pc = 78) :
    Arm64.decode (words w)[pc+7]! = some (.cbz .W64 false (.gpr 2) 20) := by
  rcases site with rfl|rfl
  · exact dec59 w
  · exact dec85 w

theorem stepPC {i : Nat} (eq : t.pc = atByte base (4*i)) :
    t.pc+4 = atByte base (4*(i+1)) := by
  rw [eq,show 4*(i+1) = 4*i+4 by omega,← plus];rfl

end Quic.HkdfExtract.ARM64
