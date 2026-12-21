import Proofs.QuicFramesOutRISCV64CryptoSites
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutCryptoWords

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

theorem Live.cryptoData {i : Nat} (e : Loaded l a) (h : Live l a s i q) :
    CryptoWords a.b (fun v => mappedBytes (mapping a s) v 8) q := by
  obtain ⟨_,m,bank,dv⟩ := h
  exact dv.cryptoWords e.geometry e.fields (fun _ fit => mappedWord fit rfl) bank (fun _ fit => mappedWord fit rfl)

theorem Live.advance {i j : Nat} {t : RAMMachine} (h : Live l a s i q) (mem : t.mem = s.mem)
    (active : Active l a t j q.app.wire.length) : Live l a t j q := by
  obtain ⟨_,m,bank,dv⟩ := h
  refine ⟨active,m,?_,dv⟩
  rw [bytes_mem_congr mem]
  exact bank

def cryptoTestLog (b : Buffers) : List Event :=
  [⟨address b.entry 474,fetchWidth (address b.entry 474) 474,[(.read,b.sprec+384,8)]⟩,
   ⟨address b.entry 478,fetchWidth (address b.entry 478) 478,[(.read,b.sprec+376,8)]⟩,
   ⟨address b.entry 482,fetchWidth (address b.entry 482) 482,[]⟩]

theorem cryptoTestScope (e : Loaded l a) : Scoped .linuxRV a.b (cryptoTestLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 474)
    (by change 474 + _ ≤ 1012;have := (fw 474).2;omega) (fw 474).1 (singleAccess
      (x := (.read,a.b.sprec+384,8)) (show reads .linuxRV a.b (a.b.sprec+384) 8 from .inl (g.spaceRead (i := 384) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 478)
    (by change 478 + _ ≤ 1012;have := (fw 478).2;omega) (fw 478).1 (singleAccess
      (x := (.read,a.b.sprec+376,8)) (show reads .linuxRV a.b (a.b.sprec+376) 8 from .inl (g.spaceRead (i := 376) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 482)
    (by change 482 + _ ≤ 1012;have := (fw 482).2;omega) (fw 482).1 noAccess) ?_
  exact .empty

theorem cryptoTest (e : Loaded l a) (start : Live l a s 474 q) :
    ∃ t, Path engine .linuxRV a.b (cryptoTestLog a.b) s t ∧
      Live l a t (if a.b.cryptoSize ≤ q.sent.toNat then 794 else 486) q := by
  have g := e.geometry
  have h := start.1
  have data := start.cryptoData e
  have p0 := h.atSite
  have ok : canRead a.b (a.b.sprec+384) 8 :=
    ⟨by decide,g.spaceAligned (i := 384) (by decide) (by decide),.inl (g.spaceRead (i := 384) (by decide))⟩
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 24) (dst := 5) (by decide +kernel)
    (inst474 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h.sprec 384 rfl (a.b.sprec+384) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have sent : mappedBytes (mapping a s) (a.b.sprec+384) 8 = q.sent.toBitVec := data.sent
  rw [sent] at r0 p1
  let u := regStep l.actualEntry 474 s 5 q.sent.toBitVec
  change At (a := a) l u 478 at p1
  have hu : Active l a u 478 q.app.wire.length := h.regNext p1 (by decide)
  have used : HasWord u 5 q.sent.toBitVec := word_set (validReg _ (by decide)) _
  have can : canRead a.b (a.b.sprec+376) 8 := ⟨by decide,g.spaceAligned (i := 376) (by decide) (by decide),.inl (g.spaceRead (i := 376) (by decide))⟩
  obtain ⟨r1,p2⟩ := one_load8 e p1 (src := 24) (dst := 6) (by decide +kernel)
    (inst478 u (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ hu.sprec 376 rfl (a.b.sprec+376) rfl can (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have sizeWord : mappedBytes (mapping a u) (a.b.sprec+376) 8 = BitVec.ofNat 64 a.b.cryptoSize := data.size
  rw [sizeWord] at r1 p2
  let v := regStep l.actualEntry 478 u 6 (BitVec.ofNat 64 a.b.cryptoSize)
  change At (a := a) l v 482 at p2
  have hv : Active l a v 482 q.app.wire.length := hu.regNext p2 (by decide)
  have sizeReg : HasWord v 6 (BitVec.ofNat 64 a.b.cryptoSize) := word_set (validReg _ (by decide)) _
  have branch := one_bgeu e p2 (lhs := 5) (rhs := 6) (target := 794) (by decide +kernel)
    (inst482 v (e.controls _ p2.frame).2.2) 312 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (used.regKeep (by decide)) sizeReg rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have base : reg s .x24 = a.b.sprec := by
    have eq : s.regs.get? .x24 = some a.b.sprec := h.sprec
    simp [reg,eq]
  have spaceBase : reg u .x24 = a.b.sprec := by
    have eq : u.regs.get? .x24 = some a.b.sprec := hu.sprec
    simp [reg,eq]
  have run := r0.path.append r1.path
  change Path engine .linuxRV a.b
    [⟨address l.actualEntry 474,fetchWidth (address l.actualEntry 474) 474,[(.read,reg s .x24+384,8)]⟩,
     ⟨address l.actualEntry 478,fetchWidth (address l.actualEntry 478) 478,[(.read,reg u .x24+376,8)]⟩] s v at run
  rw [base,spaceBase] at run
  have eq : (BitVec.ofNat 64 a.b.cryptoSize).toNat ≤ q.sent.toBitVec.toNat ↔ a.b.cryptoSize ≤ q.sent.toNat := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (cryptoSmall a.b)];rfl
  rw [cryptoTestLog,e.located.entry]
  simp only [decide_eq_true_eq,eq] at branch
  by_cases empty : a.b.cryptoSize ≤ q.sent.toNat
  · rw [if_pos empty]
    simp only [if_pos empty] at branch
    exact ⟨_,run.append branch.1.path,start.advance rfl (hv.jumpNext branch.2)⟩
  · rw [if_neg empty]
    simp only [if_neg empty] at branch
    exact ⟨_,run.append branch.1.path,start.advance rfl (hv.skipNext branch.2)⟩

end Quic.FramesOut.RISCV64
