import Proofs.QuicHkdfExtractARM64Piece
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


variable {pc : Nat}

def slotLog (base : Address) (s : State) (pc : Nat) : List Event :=
  [⟨atByte base (4*pc),4,[(.read,work s+368,8)]⟩]

theorem beginLoop (e : Entry os base s) (site : pc = 52 ∨ pc = 78)
    (arm : Armed base s t src k pc) :
    ∃ u, Path (win os) base t (slotLog base s pc) u ∧ Moving base s t u src k (pc+1) 0 := by
  have h := arm.atSite
  have ptr : t.sp+368 = spot s 1184 := by rw [h.sp];exact workAdd s 368
  have read : t.mem.canRead (t.sp+368) 8 = true := by rw [ptr];exact h.fixed.read e (by decide)
  have p := one (s:=t) (k:=pc) (h.fixed.code e) (by omega) h.pc h.live (at52 (win os) site)
    (op52_eq _ _ (workAlign e h.sp) read)
  refine ⟨op52 t,?_,⟨stepPC h.pc,h.live,h.sp,h.salt,h.ikm,h.dst,h.fixed⟩,?_,?_,?_,
    ⟨keep _,fun _ _ => rfl⟩,fun _ bad => by omega⟩
  · unfold slotLog
    rw [← h.sp]
    rcases site with rfl|rfl <;> exact p
  · simpa [atByte] using arm.source
  · simpa [atByte] using arm.dest
  · change (t.mem.read64 (t.sp+368)).setWidth 64 = _
    rw [ptr,arm.amount];rfl

def loopLog (base : Address) (s : State) (src : Address) (k pc : Nat) :=
  slotLog base s pc ++
    (testWordLog base pc ++ pieceWordLog base src (spot s k) pc 0) ++
    (testWordLog base pc ++ pieceWordLog base src (spot s k) pc 8) ++
    (testWordLog base pc ++ pieceWordLog base src (spot s k) pc 16) ++
    (testWordLog base pc ++ pieceWordLog base src (spot s k) pc 24) ++
    testWordLog base pc ++ testByteLog base pc

theorem moveAll (e : Entry os base s) (site : pc = 52 ∨ pc = 78)
    (arm : Armed base s t src k pc) (g : Source (bottom s) 1200 src) (ne : src ≠ 0)
    (hi : k+32 ≤ 928) (source : Readable s.mem src 32) :
    ∃ u, Path (win os) base t (loopLog base s src k pc) u ∧
      At base s u (4*(pc+12)) ∧ Changed s k 32 t.mem u.mem ∧
      Filled s.mem.read8 u.mem.read8 src (spot s k) := by
  obtain ⟨v0,p,h0⟩ := beginLoop e site arm
  obtain ⟨w0,q0,a0⟩ := testWord e site h0
  change Moving base s t w0 src k (pc+3) 0 at a0
  obtain ⟨v8,r0,h8⟩ := pieceWord e site g ne hi source a0 (by decide)
  obtain ⟨w8,q8,a8⟩ := testWord e site h8
  change Moving base s t w8 src k (pc+3) 8 at a8
  obtain ⟨v16,r8,h16⟩ := pieceWord e site g ne hi source a8 (by decide)
  obtain ⟨w16,q16,a16⟩ := testWord e site h16
  change Moving base s t w16 src k (pc+3) 16 at a16
  obtain ⟨v24,r16,h24⟩ := pieceWord e site g ne hi source a16 (by decide)
  obtain ⟨w24,q24,a24⟩ := testWord e site h24
  change Moving base s t w24 src k (pc+3) 24 at a24
  obtain ⟨v32,r24,h32⟩ := pieceWord e site g ne hi source a24 (by decide)
  obtain ⟨w,q,a⟩ := testWord e site h32
  change Moving base s t w src k (pc+7) 32 at a
  obtain ⟨u,r,b⟩ := testByte e site a
  change Moving base s t u src k (pc+12) 32 at b
  exact ⟨u,(((((p.trans (q0.trans r0)).trans (q8.trans r8)).trans (q16.trans r16)).trans
    (q24.trans r24)).trans q).trans r,b.atSite,b.frame,Filled.copy ne b.part⟩

end Quic.HkdfExtract.ARM64
