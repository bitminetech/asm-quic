import Proofs.QuicHkdfExtractARM64Moving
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


variable {pc : Nat} {start : State}

def plain (base : Address) (pc : Nat) : Event := ⟨atByte base (4*pc),4,[]⟩
def testWordLog (base : Address) (pc : Nat) := [plain base (pc+1),plain base (pc+2)]
def testByteLog (base : Address) (pc : Nat) := [plain base (pc+7)]

theorem testWord (e : Entry os base s) (site : pc = 52 ∨ pc = 78)
    (h : Moving base s start t src k (pc+1) i) :
    ∃ u, Path (win os) base t (testWordLog base pc) u ∧
      Moving base s start u src k (pc + if 32-i < 8 then 7 else 3) i := by
  have r := h.atSite
  have code := r.fixed.code e
  have p := one (s:=t) (k:=pc+1) code (by omega) r.pc r.live (at53 (win os) site) (op53_eq _ _)
  let v := op53 t
  have pc2 : v.pc = atByte base (4*(pc+2)) := stepPC r.pc
  have q := one (s:=v) (k:=pc+2) code (by omega) pc2 r.live (at54 (win os) site) (op54_eq _ _)
  have branch : ConditionHolds .CC v.pstate = decide (32-i < 8) := by
    change ConditionHolds .CC (AddWithCarry64 (reg t 2) (~~~8#64) true).2 = _
    rw [compareCC,h.left,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  let out := {v with pc := atByte base (4*(pc + if 32-i < 8 then 7 else 3))}
  have next : op54 v = out := by
    unfold op54 out
    rw [branch,pc2]
    by_cases fit : 32-i < 8
    · rw [decide_eq_true fit,if_pos fit,if_pos rfl,show 4*(pc+7) = 4*(pc+2)+20 by omega,← plus];rfl
    · rw [decide_eq_false fit,if_neg fit,if_neg (by decide),show 4*(pc+3) = 4*(pc+2)+4 by omega,← plus];rfl
  have path : Path (win os) base t (testWordLog base pc) (op54 v) := by
    rcases site with rfl|rfl <;> exact p.trans q
  rw [next] at path
  exact ⟨out,path,⟨rfl,r.live,r.sp,r.salt,r.ikm,r.dst,r.fixed⟩,
    h.source,h.dest,h.left,h.frame,h.part⟩

theorem testByte (e : Entry os base s) (site : pc = 52 ∨ pc = 78)
    (h : Moving base s start t src k (pc+7) i) :
    ∃ u, Path (win os) base t (testByteLog base pc) u ∧
      Moving base s start u src k (pc + if 32-i = 0 then 12 else 8) i := by
  have r := h.atSite
  have p := one (s:=t) (k:=pc+7) (r.fixed.code e) (by omega) r.pc r.live (at59 (win os) site) (op59_eq _ _)
  have zero : (reg t 2 == 0) = decide (32-i = 0) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,h.left,← BitVec.toNat_inj,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  let out := {t with pc := atByte base (4*(pc + if 32-i = 0 then 12 else 8))}
  have next : op59 t = out := by
    unfold op59 out
    rw [zero,r.pc]
    by_cases fit : 32-i = 0
    · rw [decide_eq_true fit,if_pos fit,if_pos rfl,show 4*(pc+12) = 4*(pc+7)+20 by omega,← plus];rfl
    · rw [decide_eq_false fit,if_neg fit,if_neg (by decide),show 4*(pc+8) = 4*(pc+7)+4 by omega,← plus];rfl
  have path : Path (win os) base t (testByteLog base pc) (op59 t) := by
    rcases site with rfl|rfl <;> exact p
  rw [next] at path
  exact ⟨out,path,⟨rfl,r.live,r.sp,r.salt,r.ikm,r.dst,r.fixed⟩,
    h.source,h.dest,h.left,h.frame,h.part⟩

def pieceWordLog (base src dst : Address) (pc i : Nat) : List Event :=
  [⟨atByte base (4*(pc+3)),4,[(.read,atByte src i,8)]⟩,
   ⟨atByte base (4*(pc+4)),4,[(.write,atByte dst i,8)]⟩,plain base (pc+5),plain base (pc+6)]

theorem pieceWord (e : Entry os base s) (site : pc = 52 ∨ pc = 78)
    (g : Source (bottom s) 1200 src) (ne : src ≠ 0) (hi : k+32 ≤ 928)
    (source : Readable s.mem src 32)
    (h : Moving base s start t src k (pc+3) i) (fit : i+8 ≤ 32) :
    ∃ u, Path (win os) base t (pieceWordLog base src (spot s k) pc i) u ∧
      Moving base s start u src k (pc+1) (i+8) := by
  have r := h.atSite
  have read : t.mem.canRead (reg t 1) 8 = true := by
    rw [h.source];exact r.fixed.stable.keep.readable _ _ (source i _ fit)
  have write : t.mem.canWrite (reg t 0) 8 = true := by
    rw [h.dest,plus];exact r.fixed.permit e (by omega)
  have code := r.fixed.code e
  have p := one (s:=t) (k:=pc+3) code (by omega) r.pc r.live (at55 (win os) site) (op55_eq _ _ read)
  let v := op55 t
  have pc1 : v.pc = atByte base (4*(pc+4)) := stepPC r.pc
  have p1 := one (s:=v) (k:=pc+4) code (by omega) pc1 r.live (at56 (win os) site) (op56_eq _ _ write)
  let w := op56 v
  have pc2 : w.pc = atByte base (4*(pc+5)) := stepPC pc1
  have store := appendWord e h g ne hi fit
  have mem : w.mem = t.mem.write64 (reg t 0) (t.mem.read64 (reg t 1)) := by
    change t.mem.write64 (reg t 0) (((t.mem.read64 (reg t 1)).setWidth 64).setWidth 64) = _
    simp
  have ready : Local s w.mem := by rw [mem];exact store.1
  have code2 := ready.code e
  have p2 := one (s:=w) (k:=pc+5) code2 (by omega) pc2 r.live (at57 (win os) site) (op57_eq _ _)
  let z := op57 w
  have pc3 : z.pc = atByte base (4*(pc+6)) := stepPC pc2
  have p3 := one (s:=z) (k:=pc+6) code2 (by omega) pc3 r.live (at58 (win os) site) (op58_eq _ _)
  have path : Path (win os) base t (pieceWordLog base src (spot s k) pc i) (op58 z) := by
    unfold pieceWordLog
    rw [← h.source,← h.dest]
    rcases site with rfl|rfl <;> exact p.trans (p1.trans (p2.trans p3))
  refine ⟨op58 z,path,⟨?_,r.live,r.sp,r.salt,r.ikm,r.dst,ready⟩,?_,?_,?_,?_,?_⟩
  · change z.pc+(-20) = _
    rw [pc3,show 4*(pc+6) = 4*(pc+1)+20 by omega,← plus]
    unfold atByte;bv_omega
  · change reg t 1+8 = _
    rw [h.source];exact plus _ _ 8
  · change reg t 0+8 = _
    rw [h.dest];exact plus _ _ 8
  · change reg t 2-8 = _
    rw [h.left,show 32-i = 32-(i+8)+8 by omega,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ (BitVec.ofNat 64 8)
  · change Changed s k 32 start.mem w.mem
    rw [mem];exact store.2.1
  · change ∀ q < i+8, w.mem.read8 (atByte (spot s k) q) = s.mem.read8 (atByte src q)
    rw [mem];exact store.2.2

end Quic.HkdfExtract.ARM64
