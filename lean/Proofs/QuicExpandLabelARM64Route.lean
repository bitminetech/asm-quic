import Proofs.QuicExpandLabelARM64Aligned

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

theorem Outer.trans {w : Bool} {xs ys} (p : Outer w base s xs t) (q : Outer w base t ys u) :
    Outer w base s (xs ++ ys) u := by
  induction p with
  | done => exact q
  | cons h _ ih => exact .cons h (ih q)

theorem Held.trans (h : Held s t) (g : Held t u) : Held s u :=
  ⟨g.r19.trans h.r19,
   g.r20.trans h.r20,
   g.r21.trans h.r21,
   g.r22.trans h.r22,
   g.r23.trans h.r23,
   g.r24.trans h.r24,
   g.r25.trans h.r25,
   g.r26.trans h.r26⟩

structure Moved (s t u : State) (src dst : Address) (n : Nat) : Prop where
  saved : Held t u
  keep : Retained t.mem u.mem
  cells : ∀ p, ¬ within dst n p → ¬ within (spot s 1392) 16 p → u.mem.cells p = t.mem.cells p
  data : ∀ i < n, u.mem.read8 (atByte dst i) = t.mem.read8 (atByte src i)

def routeLog (base : Address) (s : State) (src dst : Address) (pc n : Nat) : List Segment :=
  .body (checkLog base (work s) pc) ::
    if both dst src then alignedLog base s src dst pc n
    else [.body (loopLog base (work s) src dst (pc+10) n)]

theorem route (e : Entry os base s) (site : pc = 42 ∨ pc = 67 ∨ pc = 112)
    (g : Transfer s src dst n)
    (sr : ∀ p, within src n p → ¬ within (spot s 1392) 16 p)
    (dr : ∀ p, within dst n p → ¬ within (spot s 1392) 16 p)
    (h : At base s t (4*pc)) (a : reg t 0 = dst) (b : reg t 1 = src) (c : reg t 2 = BitVec.ofNat 64 n) :
    ∃ u, Outer (win os) base t (routeLog base s src dst pc n) u ∧
      At base s u (4*(pc+22)) ∧ reg u 0 = atByte dst n ∧ Moved s t u src dst n := by
  obtain ⟨v,p,arm,held,delta⟩ := check e site h a b c
  have finish {u : State} (cp : Copied v u src dst n) : Moved s t u src dst n := by
    refine ⟨held.trans cp.saved,delta.keep.trans cp.keep,
      fun x hx sep => (cp.cells x hx).trans (delta.cells x sep),?_⟩
    intro i hi
    rw [cp.data i hi]
    simp only [Memory.read8,delta.cells _ (sr _ (inside g.srcEnd hi))]
  unfold routeLog
  by_cases aligned : both dst src = true
  · rw [if_pos aligned] at arm ⊢
    obtain ⟨u,q,r,out,cp⟩ := alignedPath e site g dr arm
    exact ⟨u,.cons (.body p) q,r,out,finish cp⟩
  · rw [if_neg aligned] at arm ⊢
    have leg : pc+10 = 52 ∨ pc+10 = 77 ∨ pc+10 = 122 := by omega
    have len : v.mem.read64 (work s+560) = BitVec.ofNat 64 n := by
      rw [show work s+560 = spot s 1392 from workAdd s 560];exact arm.amount
    obtain ⟨u,q,r,out,cp⟩ := runLoop e leg g arm.atSite arm.source arm.dest len
    exact ⟨u,.cons (.body p) (.cons (.body q) (.done _)),r,out,finish cp⟩

open Quic.Copy.ARM64 (expectedTrace loopTrace coreTrace chunkWidth)

theorem loopBytes (base dst src : Address) (n : Nat) :
    (loopTrace base dst src n false).length = 5*n+3 := by
  induction n generalizing dst src with
  | zero => rw [loopTrace];rfl
  | succ n ih =>
    rw [loopTrace,if_pos (by change 1 ≤ n+1;omega)]
    simp only [List.length_append,show chunkWidth false = 1 by rfl,Nat.add_sub_cancel,ih]
    simp [coreTrace];omega

theorem loopWords (base dst src : Address) (n : Nat) :
    (loopTrace base dst src n true).length = 6*(n/8)+5*(n%8)+5 := by
  induction n using Nat.strongRecOn generalizing dst src with
  | ind n ih =>
    rw [loopTrace]
    by_cases h : 8 ≤ n
    · rw [if_pos (show chunkWidth true ≤ n from h)]
      simp only [List.length_append,show chunkWidth true = 8 by rfl,ih (n-8) (by omega)]
      simp [coreTrace];omega
    · rw [if_neg (show ¬chunkWidth true ≤ n from h)]
      simp [loopBytes];omega

theorem routeBound (base : Address) (s : State) (src dst : Address) (pc : Nat) (hi : n ≤ 64) :
    steps (routeLog base s src dst pc n) ≤ 99 := by
  unfold routeLog
  split <;> simp [steps,Segment.steps,checkLog,alignedLog,copyLog,expectedTrace,loopWords] <;> omega

#print axioms route
end Quic.ExpandLabel.ARM64
