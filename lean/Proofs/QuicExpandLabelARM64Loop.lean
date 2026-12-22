import Proofs.QuicExpandLabelARM64Piece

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

theorem runWord (e : Entry os base s) (site : pc = 52 ∨ pc = 77 ∨ pc = 122)
    (g : Transfer s src dst n)
    (h : Moving base s start t src dst n (pc+1) i) (fit : i+8*j ≤ n) :
    ∃ u, Path (win os) base t (seriesWord base src dst pc i j) u ∧
      Moving base s start u src dst n (pc+1) (i+8*j) := by
  induction j with
  | zero => exact ⟨t,.done _,h⟩
  | succ j ih =>
    obtain ⟨v,p,middle⟩ := ih (by omega)
    obtain ⟨w,q,next⟩ := testWord e site g.count middle
    rw [if_neg (by omega)] at next
    obtain ⟨u,f,out⟩ := pieceWord e site g next (by omega)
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

theorem runByte (e : Entry os base s) (site : pc = 52 ∨ pc = 77 ∨ pc = 122)
    (g : Transfer s src dst n)
    (h : Moving base s start t src dst n (pc+7) i) (fit : i+1*j ≤ n) :
    ∃ u, Path (win os) base t (seriesByte base src dst pc i j) u ∧
      Moving base s start u src dst n (pc+7) (i+1*j) := by
  induction j with
  | zero => exact ⟨t,.done _,h⟩
  | succ j ih =>
    obtain ⟨v,p,middle⟩ := ih (by omega)
    obtain ⟨w,q,next⟩ := testByte e site g.count middle
    rw [if_neg (by omega)] at next
    obtain ⟨u,f,out⟩ := pieceByte e site g next (by omega)
    rw [seriesByte,show i+1*(j+1) = i+1*j+1 by omega]
    exact ⟨u,p.trans (q.trans f),out⟩

def loopLog (base sp src dst : Address) (pc n : Nat) : List Event :=
  [⟨offset base (4*pc),4,[(.read,sp+560,8)]⟩] ++
    (seriesWord base src dst pc 0 (n/8) ++ (testWordLog base pc ++
      (seriesByte base src dst pc (8*(n/8)) (n%8) ++ testByteLog base pc)))

@[simp] theorem loopLength (base sp src dst : Address) (pc n : Nat) :
    (loopLog base sp src dst pc n).length = 4+6*(n/8)+5*(n%8) := by
  simp [loopLog,testWordLog,testByteLog];omega

theorem runLoop (e : Entry os base s) (site : pc = 52 ∨ pc = 77 ∨ pc = 122)
    (g : Transfer s src dst n)
    (h : At base s t (4*pc)) (sr : reg t 1 = src) (outAt : reg t 0 = dst)
    (size : t.mem.read64 (work s+560) = BitVec.ofNat 64 n) :
    ∃ u, Path (win os) base t (loopLog base (work s) src dst pc n) u ∧
      At base s u (4*(pc+12)) ∧ reg u 0 = atByte dst n ∧ Copied t u src dst n := by
  have rd : t.mem.canRead (t.sp+560) 8 = true := by
    rw [h.sp,show work s+560 = spot s 1392 from workAdd s 560]
    exact h.fixed.keep.readable _ _ (e.stackRead 1392 8 (by decide))
  have p := one (s:=t) (k:=pc+0) (h.fixed.code e) (by omega) h.pc h.live (at52 (win os) site)
    (op52_eq _ _ (workAlign e h.sp) rd)
  have start : Moving base s t (op52 t) src dst n (pc+1) 0 := by
    refine ⟨⟨stepPC h.pc,h.live,h.sp,h.fixed⟩,?_,?_,?_,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,keep _,fun _ _ => rfl,fun _ bad => by omega⟩
    · simpa [atByte] using sr
    · simpa [atByte] using outAt
    · change (t.mem.read64 (t.sp+560)).setWidth 64 = _
      rw [h.sp,size,BitVec.setWidth_eq];rfl
  obtain ⟨v,q,word⟩ := runWord e site g start (j:=n/8) (by omega)
  rw [Nat.zero_add] at word
  obtain ⟨w,f,byte⟩ := testWord e site g.count word
  rw [if_pos (by omega)] at byte
  obtain ⟨y,r,last⟩ := runByte e site g byte (j:=n%8) (by omega)
  rw [show 8*(n/8)+1*(n%8) = n by omega] at last
  obtain ⟨u,z,out⟩ := testByte e site g.count last
  rw [if_pos (by omega)] at out
  refine ⟨u,?_,out.atSite,out.dest,out.saved,out.keep,out.cells,out.part⟩
  unfold loopLog
  rw [← h.sp]
  rcases site with rfl|rfl|rfl <;> exact p.trans (q.trans (f.trans (r.trans z)))

#print axioms runLoop
end Quic.ExpandLabel.ARM64
