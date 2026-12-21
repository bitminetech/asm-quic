import Proofs.QuicPacketBuildRISCV64TokenTest

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered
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

def tokenSetupLog (b : Buffers) : List Event :=
  [⟨address b.entry 308,fetchWidth (address b.entry 308) 308,[(.read,b.connection+328,8)]⟩,
   ⟨address b.entry 312,fetchWidth (address b.entry 312) 312,[]⟩,
   ⟨address b.entry 314,fetchWidth (address b.entry 314) 314,[]⟩]

theorem tokenSetupScope (e : Loaded l a) : Scoped .linuxRV a.b (tokenSetupLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 308)
    (by change 308 + _ ≤ 520;have := (fw 308).2;omega) (fw 308).1 (singleAccess
      (x := (.read,a.b.connection+328,8)) (show reads .linuxRV a.b (a.b.connection+328) 8 from .inl (g.connectionRead (i := 328) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 312)
    (by change 312 + _ ≤ 520;have := (fw 312).2;omega) (fw 312).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 314)
    (by change 314 + _ ≤ 520;have := (fw 314).2;omega) (fw 314).1 noAccess) ?_
  exact .empty

theorem tokenSetup (e : Loaded l a) (c : NeedToken l a s) :
    ∃ t, Path engine .linuxRV a.b (tokenSetupLog a.b) s t ∧
      ReadyMove l a t .token (tokenMove a.b) (kept a) (sizedBytes a.b (bytes a a.initial)) := by
  have g := e.geometry
  have h := c.active
  have hit : inside a.b.state (a.b.connection+328) 8 := g.connectionRead (i := 328) (by decide)
  have fit : (a.b.connection+328).toNat+8 ≤ 2^64 := subvalid g.state hit
  have value : mappedBytes (mapping a s) (a.b.connection+328) 8 = BitVec.ofNat 64 a.b.tokenOffset :=
    (mappedWord fit rfl).trans (c.placed.tokenOffset g e.fields (mappedWord fit rfl))
  obtain ⟨r0,p1⟩ := one_load8 e h.atSite (src := 9) (dst := 11) (by decide +kernel)
    (inst308 s (e.controls _ h.atSite.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.connection 328 rfl (a.b.connection+328) rfl
    ⟨by decide,g.connectionAligned (i := 328) (by decide) (by decide),.inl hit⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [value] at r0 p1
  let u := regStep l.actualEntry 308 s 11 (BitVec.ofNat 64 a.b.tokenOffset)
  change At (a := a) l u 312 at p1
  have hu := h.regNext p1 (by decide)
  have off : HasWord u 11 (BitVec.ofNat 64 a.b.tokenOffset) := word_set (validReg _ (by decide)) _
  have see : reg s .x9 = a.b.connection := by
    have eq : s.regs.get? .x9 = some a.b.connection := h.connection
    simp [reg,eq]
  change Runs a [⟨address l.actualEntry 308,fetchWidth (address l.actualEntry 308) 308,
    [(.read,reg s .x9+328,8)]⟩] s u at r0
  rw [see] at r0
  obtain ⟨r1,p2⟩ := one_add e p1 (lhs := 11) (rhs := 25) (dst := 11) (by decide +kernel)
    (inst312 u (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ off hu.arena rfl
  rw [show BitVec.ofNat 64 a.b.tokenOffset+a.b.arena = a.b.token by rw [BitVec.add_comm];rfl] at r1 p2
  let v := regStep l.actualEntry 312 u 11 a.b.token
  change At (a := a) l v 314 at p2
  have hv := hu.regNext p2 (by decide)
  have src : HasWord v 11 a.b.token := word_set (validReg _ (by decide)) _
  have cnt : HasWord v 23 (BitVec.ofNat 64 (retryCount a.b)) :=
    (c.token.regKeep (by decide)).regKeep (by decide)
  obtain ⟨r2,p3⟩ := one_add e p2 (lhs := 0) (rhs := 23) (dst := 12) (by decide +kernel)
    (inst314 v (e.controls _ p2.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl cnt rfl
  rw [show (0 : Address)+BitVec.ofNat 64 (retryCount a.b) = BitVec.ofNat 64 (retryCount a.b) by simp] at r2 p3
  rw [tokenSetupLog,e.located.entry]
  exact ⟨_,(r0.append (r1.append r2)).path,hv.regNext p3 (by decide),
    ((c.sprec.regKeep (by decide)).regKeep (by decide)).regKeep (by decide),c.placed,
    ((c.dst.regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    src.regKeep (by decide),word_set (validReg _ (by decide)) _⟩

end Quic.PacketBuild.RISCV64
