import Proofs.QuicFramesOutRISCV64CryptoMinSites
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutCryptoMin

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

variable {q : Quic.FramesOut.State}

def minBaseLog (b : Buffers) : List Event :=
  [⟨address b.entry 522,fetchWidth (address b.entry 522) 522,[]⟩,
   ⟨address b.entry 526,fetchWidth (address b.entry 526) 526,[(.read,b.sprec+384,8)]⟩,
   ⟨address b.entry 530,fetchWidth (address b.entry 530) 530,[(.read,b.sprec+376,8)]⟩,
   ⟨address b.entry 534,fetchWidth (address b.entry 534) 534,[]⟩,
   ⟨address b.entry 538,fetchWidth (address b.entry 538) 538,[]⟩]

theorem minBaseScope (e : Loaded l a) : Scoped .linuxRV a.b (minBaseLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 522)
    (by change 522 + _ ≤ 1012;have := (fw 522).2;omega) (fw 522).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 526)
    (by change 526 + _ ≤ 1012;have := (fw 526).2;omega) (fw 526).1 (singleAccess
      (x := (.read,a.b.sprec+384,8)) (show reads .linuxRV a.b (a.b.sprec+384) 8 from .inl (g.spaceRead (i := 384) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 530)
    (by change 530 + _ ≤ 1012;have := (fw 530).2;omega) (fw 530).1 (singleAccess
      (x := (.read,a.b.sprec+376,8)) (show reads .linuxRV a.b (a.b.sprec+376) 8 from .inl (g.spaceRead (i := 376) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 534)
    (by change 534 + _ ≤ 1012;have := (fw 534).2;omega) (fw 534).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 538)
    (by change 538 + _ ≤ 1012;have := (fw 538).2;omega) (fw 538).1 noAccess) ?_
  exact .empty

def minExtraLog (b : Buffers) : List Event :=
  [⟨address b.entry 542,fetchWidth (address b.entry 542) 542,[]⟩]

theorem minExtraScope (e : Loaded l a) : Scoped .linuxRV a.b (minExtraLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 542)
    (by change 542 + _ ≤ 1012;have := (fw 542).2;omega) (fw 542).1 noAccess) ?_
  exact .empty


def minLog (b : Buffers) (q : Quic.FramesOut.State) := minBaseLog b ++ if takeAll b q then [] else minExtraLog b

theorem minScope (e : Loaded l a) (q : Quic.FramesOut.State) :
    Scoped .linuxRV a.b (minLog a.b q) := by
  unfold minLog
  apply (minBaseScope e).append
  split
  · exact .empty
  · exact minExtraScope e

theorem minLength (b : Buffers) (q : Quic.FramesOut.State) : (minLog b q).length ≤ 7 := by
  unfold minLog
  split <;> exact Nat.le_of_ble_eq_true rfl

def Chosen (b : Buffers) (t : RAMMachine) (q : Quic.FramesOut.State) :=
  HasWord t 5 q.sent.toBitVec ∧ HasWord t 28 (sendWord b q)

theorem selectMin (e : Loaded l a) (start : Live l a s 522 q) (budget : BudgetReg a.b s q)
    (go : emitCrypto a.b q = true) :
    ∃ t, Path engine .linuxRV a.b (minLog a.b q) s t ∧
      Live l a t 544 q ∧ Chosen a.b t q := by
  have g := e.geometry
  have h := start.1
  have data := start.cryptoData e
  have fit : a.b.start + q.app.wire.length ≤ 1184 := by
    obtain ⟨_,_,_,dv⟩ := start
    exact dv.room
  obtain ⟨sub,nextPC⟩ := one_sub e h.atSite (lhs := 7) (rhs := 28) (dst := 7) (by decide +kernel)
    (inst522 s (e.controls _ h.atSite.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ budget.1 budget.2 rfl
  let first := regStep l.actualEntry 522 s 7 (payloadRoom a.b q)
  change At (a := a) l first 526 at nextPC
  have next : Active l a first 526 q.app.wire.length := h.regNext nextPC (by decide)
  have room : HasWord first 7 (payloadRoom a.b q) := word_set (validReg _ (by decide)) _
  have p0 := next.atSite
  have ok : canRead a.b (a.b.sprec+384) 8 :=
    ⟨by decide,g.spaceAligned (i := 384) (by decide) (by decide),.inl (g.spaceRead (i := 384) (by decide))⟩
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 24) (dst := 5) (by decide +kernel)
    (inst526 first (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ next.sprec 384 rfl (a.b.sprec+384) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have sent : mappedBytes (mapping a first) (a.b.sprec+384) 8 = q.sent.toBitVec := data.sent
  rw [sent] at r0 p1
  let u := regStep l.actualEntry 526 first 5 q.sent.toBitVec
  change At (a := a) l u 530 at p1
  have hu : Active l a u 530 q.app.wire.length := next.regNext p1 (by decide)
  have used : HasWord u 5 q.sent.toBitVec := word_set (validReg _ (by decide)) _
  have can : canRead a.b (a.b.sprec+376) 8 := ⟨by decide,g.spaceAligned (i := 376) (by decide) (by decide),.inl (g.spaceRead (i := 376) (by decide))⟩
  obtain ⟨r1,p2⟩ := one_load8 e p1 (src := 24) (dst := 6) (by decide +kernel)
    (inst530 u (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ hu.sprec 376 rfl (a.b.sprec+376) rfl can (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have sizeWord : mappedBytes (mapping a u) (a.b.sprec+376) 8 = BitVec.ofNat 64 a.b.cryptoSize := data.size
  rw [sizeWord] at r1 p2
  let v := regStep l.actualEntry 530 u 6 (BitVec.ofNat 64 a.b.cryptoSize)
  change At (a := a) l v 534 at p2
  have hv : Active l a v 534 q.app.wire.length := hu.regNext p2 (by decide)
  have sizeReg : HasWord v 6 (BitVec.ofNat 64 a.b.cryptoSize) := word_set (validReg _ (by decide)) _
  have rem : HasWord v 7 (payloadRoom a.b q) := (room.regKeep (by decide)).regKeep (by decide)
  have prev : HasWord v 5 q.sent.toBitVec := used.regKeep (by decide)
  obtain ⟨sub2,p3⟩ := one_sub e p2 (lhs := 6) (rhs := 5) (dst := 28) (by decide +kernel)
    (inst534 v (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ sizeReg prev rfl
  let w := regStep l.actualEntry 534 v 28 (unsent a.b q)
  change At (a := a) l w 538 at p3
  have hw : Active l a w 538 q.app.wire.length := hv.regNext p3 (by decide)
  have src : HasWord w 28 (unsent a.b q) := word_set (validReg _ (by decide)) _
  have saved : HasWord w 5 q.sent.toBitVec := prev.regKeep (by decide)
  have room' : HasWord w 7 (payloadRoom a.b q) := rem.regKeep (by decide)
  have branch := one_bgeu e p3 (lhs := 7) (rhs := 28) (target := 544) (by decide +kernel)
    (inst538 w (e.controls _ p3.frame).2.2) 6 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) room' src rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have base : reg first .x24 = a.b.sprec := by
    have eq : first.regs.get? .x24 = some a.b.sprec := next.sprec
    simp [reg,eq]
  have base' : reg u .x24 = a.b.sprec := by
    have eq : u.regs.get? .x24 = some a.b.sprec := hu.sprec
    simp [reg,eq]
  have run := r0.path.append r1.path
  change Path engine .linuxRV a.b
    [⟨address l.actualEntry 526,fetchWidth (address l.actualEntry 526) 526,[(.read,reg first .x24+384,8)]⟩,
     ⟨address l.actualEntry 530,fetchWidth (address l.actualEntry 530) 530,[(.read,reg u .x24+376,8)]⟩] first v at run
  rw [base,base'] at run
  rw [minLog,minBaseLog,minExtraLog,e.located.entry]
  simp only [decide_eq_true_eq,takeAllIff fit go] at branch
  by_cases pick : takeAll a.b q
  · simp only [if_pos pick,List.append_nil] at branch ⊢
    rw [sendWordAll go pick] at src
    exact ⟨_,sub.path.append (run.append (sub2.path.append branch.1.path)),
      start.advance rfl (hw.jumpNext branch.2),saved.jump,src.jump⟩
  · simp only [if_neg pick] at branch ⊢
    let y := skipStep l.actualEntry 538 w
    have yy : At (a := a) l y 542 := branch.2
    have hy := hw.skipNext yy
    have source : HasWord y 7 (payloadRoom a.b q) := room'.skip
    obtain ⟨mv,p4⟩ := one_add e yy (lhs := 0) (rhs := 7) (dst := 28) (by decide +kernel)
      (inst542 y (e.controls _ yy.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
      (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl source rfl
    rw [show (0 : Address) + payloadRoom a.b q = sendWord a.b q by simp [sendWordPart fit go pick]] at mv p4
    exact ⟨_,sub.path.append (run.append (sub2.path.append (branch.1.path.append mv.path))),
      start.advance rfl (hy.regNext p4 (by decide)),saved.skip.regKeep (by decide),
      word_set (validReg _ (by decide)) _⟩

end Quic.FramesOut.RISCV64
