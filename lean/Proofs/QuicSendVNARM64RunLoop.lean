import Proofs.QuicSendVNARM64Piece
namespace Quic.SendVN.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}


variable {src : Address} {pc n : Nat} {xs : List UInt8}

def seriesWord (base src dst : Address) (pc i : Nat) : Nat → List Event
  | 0 => []
  | j+1 => seriesWord base src dst pc i j ++
      (testWordLog base pc ++ pieceWordLog base src dst pc (i+8*j))

@[simp] theorem seriesWordLength (base src dst : Address) (pc i j : Nat) :
    (seriesWord base src dst pc i j).length = 6*j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [seriesWord,List.length_append,ih]
    simp [testWordLog,pieceWordLog,Nat.mul_succ]

theorem runWord (e : Entry os base s) (site : pc = 76 ∨ pc = 101)
    (g : Range s src (64+k) n) (source : Readable s.mem src n)
    (h : Moving base s t (pc+1) src k n i xs) (fit : i+8*j ≤ n) :
    ∃ u, Path base t (seriesWord base src (offset (data s).slot (64+k)) pc i j) u ∧
      Moving base s u (pc+1) src k n (i+8*j) xs := by
  induction j with
  | zero => exact ⟨t,.done _,h⟩
  | succ j ih =>
    obtain ⟨v,p,middle⟩ := ih (by omega)
    obtain ⟨w,q,next⟩ := testWord e site middle g.count
    rw [if_neg (by omega)] at next
    obtain ⟨u,f,out⟩ := pieceWord e site g source next (by omega)
    rw [seriesWord,show i+8*(j+1) = i+8*j+8 by omega]
    exact ⟨u,p.trans (q.trans f),out⟩

def seriesByte (base src dst : Address) (pc i : Nat) : Nat → List Event
  | 0 => []
  | j+1 => seriesByte base src dst pc i j ++
      (testByteLog base pc ++ pieceByteLog base src dst pc (i+1*j))

@[simp] theorem seriesByteLength (base src dst : Address) (pc i j : Nat) :
    (seriesByte base src dst pc i j).length = 5*j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [seriesByte,List.length_append,ih]
    simp [testByteLog,pieceByteLog,Nat.mul_succ]

theorem runByte (e : Entry os base s) (site : pc = 76 ∨ pc = 101)
    (g : Range s src (64+k) n) (source : Readable s.mem src n)
    (h : Moving base s t (pc+7) src k n i xs) (fit : i+1*j ≤ n) :
    ∃ u, Path base t (seriesByte base src (offset (data s).slot (64+k)) pc i j) u ∧
      Moving base s u (pc+7) src k n (i+1*j) xs := by
  induction j with
  | zero => exact ⟨t,.done _,h⟩
  | succ j ih =>
    obtain ⟨v,p,middle⟩ := ih (by omega)
    obtain ⟨w,q,next⟩ := testByte e site middle g.count
    rw [if_neg (by omega)] at next
    obtain ⟨u,f,out⟩ := pieceByte e site g source next (by omega)
    rw [seriesByte,show i+1*(j+1) = i+1*j+1 by omega]
    exact ⟨u,p.trans (q.trans f),out⟩

def loopLog (base sp src dst : Address) (pc n : Nat) : List Event :=
  [⟨offset base (4*pc),4,[(.read,sp+96,8)]⟩] ++
    (seriesWord base src dst pc 0 (n/8) ++ (testWordLog base pc ++
      (seriesByte base src dst pc (8*(n/8)) (n%8) ++ testByteLog base pc)))

@[simp] theorem loopLength (base sp src dst : Address) (pc n : Nat) :
    (loopLog base sp src dst pc n).length = 4+6*(n/8)+5*(n%8) := by
  simp [loopLog,testWordLog,testByteLog];omega

theorem runLoop (e : Entry os base s) (site : pc = 76 ∨ pc = 101)
    (g : Range s src (64+k) n) (source : Readable s.mem src n)
    (h : At base s t (4*pc) (changed s)) (sr : reg t 1 = src)
    (dst : reg t 0 = offset (data s).slot (64+k))
    (size : t.mem.read64 (stack s+96) = BitVec.ofNat 64 n)
    (slot : reg t 22 = (data s).slot) (part : Payload s t.mem k xs) :
    ∃ u, Path base t (loopLog base (stack s) src (offset (data s).slot (64+k)) pc n) u ∧
      At base s u (4*(pc+12)) (changed s) ∧ reg u 0 = offset (offset (data s).slot (64+k)) n ∧
      reg u 22 = (data s).slot ∧ Payload s u.mem (k+n) (xs ++ collect s.mem.read8 src n) := by
  have rd : t.mem.canRead (t.sp+96) 8 = true := by
    rw [h.sp];exact h.ready.stable.stackRead e (i:=96) (by decide)
  have p := one (s:=t) (k:=pc) (h.ready.stable.code e) (by omega) h.pc h.live (at41 site)
    (op41_eq _ _ (stackAlign e h.sp) rd)
  have start : Moving base s (op41 t) (pc+1) src k n 0 xs := by
    refine ⟨⟨stepPC h.pc,h.live,h.sp,h.header,h.size,h.event,h.scratch,h.node,h.ready⟩,
      ?_,?_,?_,slot,?_⟩
    · simpa [offset] using sr
    · simpa [offset] using dst
    · change (t.mem.read64 (t.sp+96)).setWidth 64 = _
      rw [h.sp,size,BitVec.setWidth_eq];rfl
    · simpa [collect] using part
  obtain ⟨v,q,word⟩ := runWord e site g source start (j:=n/8) (by omega)
  rw [Nat.zero_add] at word
  obtain ⟨w,f,byte⟩ := testWord e site word g.count
  rw [if_pos (by omega)] at byte
  obtain ⟨y,r,last⟩ := runByte e site g source byte (j:=n%8) (by omega)
  rw [show 8*(n/8)+1*(n%8) = n by omega] at last
  obtain ⟨u,z,out⟩ := testByte e site last g.count
  rw [if_pos (by omega)] at out
  refine ⟨u,?_,out.atSite,out.dstReg,out.slot,out.part⟩
  unfold loopLog
  rw [← h.sp]
  rcases site with rfl|rfl <;> exact p.trans (q.trans (f.trans (r.trans z)))

#print axioms runLoop
end Quic.SendVN.ARM64
