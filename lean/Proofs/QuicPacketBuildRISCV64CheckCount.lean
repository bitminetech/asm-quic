import Proofs.QuicPacketBuildRISCV64AfterFrames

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

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

open Quic.AppFrames.Registered (Views)
variable {xs : List UInt8} {gap : Nat} {d : FrameMap .linuxRV} {t : RAMMachine} {es : FramesLog}

open Quic.StreamFree.Registered (wordAt written)

def inspectLog (b : Buffers) : List Event :=
  [⟨address b.entry 466,fetchWidth (address b.entry 466) 466,[(.read,scratchAt .linuxRV b 24,8)]⟩,
   ⟨address b.entry 468,fetchWidth (address b.entry 468) 468,[]⟩]

theorem inspectScope (e : Loaded l a) : Scoped .linuxRV a.b (inspectLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 466)
    (by change 466 + _ ≤ 520;have := (fw 466).2;omega) (fw 466).1 (singleAccess
      (x := (.read,scratchAt .linuxRV a.b 24,8)) (g.reportRead))) ?_
  refine Scoped.cons (g.observed (d := 468)
    (by change 468 + _ ≤ 520;have := (fw 468).2;omega) (fw 468).1 noAccess) ?_
  exact .empty

structure Pending (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) : Prop where
  active : Active l a t 472 a.b.cursor
  sprec : HasWord t 24 a.b.sprec
  reply : Reported .linuxRV a.b (bytes a a.initial) (bytes a t) (kept a)
  value : HasWord t 5 (BitVec.ofNat 64 (payloadSize a.b (bytes a a.initial)))

theorem checkCount (e : Loaded l a) (c : AfterFrames l a s) :
    ∃ t, Path engine .linuxRV a.b (inspectLog a.b) s t ∧
      (if payloadSize a.b (bytes a a.initial) = 0 then AtReturn l a t else Pending l a t) := by
  have h := c.active
  have g := e.geometry
  let v := wordAt (bytes a s) (scratchAt .linuxRV a.b 24)
  have eq : v = (BitVec.ofNat 64 (payloadSize a.b (bytes a a.initial))) := by
    rw [← c.reply.count]
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have test : v = 0 ↔ payloadSize a.b (bytes a a.initial) = 0 := by
    rw [← c.reply.count,← BitVec.toNat_inj]
    rfl
  have num : mappedBytes (mapping a s) (scratchAt .linuxRV a.b 24) 8 = v :=
    mappedWord (subvalid g.scratch g.framesOut) rfl
  obtain ⟨r0,p1⟩ := one_load8 e h.atSite (src := 2) (dst := 5) (by decide +kernel)
    (inst466 s (e.controls _ h.atSite.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.sp 136 rfl (scratchAt .linuxRV a.b 24) rfl
    ⟨by decide,g.sharedAlign (i := 24) (by decide) (by decide),g.reportRead⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [num] at r0 p1
  let u := regStep l.actualEntry 466 s 5 v
  change At (a := a) l u 468 at p1
  have hu := h.regNext p1 (by decide)
  have sp1 : HasWord u 24 a.b.sprec := c.sprec.regKeep (by decide)
  have val : HasWord u 5 v := word_set (validReg _ (by decide)) _
  have see : reg s .x2+136 = scratchAt .linuxRV a.b 24 := by
    have key : s.regs.get? .x2 = some (a.b.fp .linuxRV) := h.sp
    simp [reg,key];rfl
  change Runs a [⟨address l.actualEntry 466,fetchWidth (address l.actualEntry 466) 466,
    [(.read,reg s .x2+136,8)]⟩] s u at r0
  rw [see] at r0
  have branch := one_branch e p1 (lhs := 5) (rhs := 0) (target := 486) (by decide +kernel)
    (inst468 u (e.controls _ p1.frame).2.2) .eq 18 _ 0 (.inr (validReg _ (by decide)))
    (.inl rfl) val rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,test] at branch
  rw [inspectLog,e.located.entry]
  by_cases take : payloadSize a.b (bytes a a.initial) = 0
  · simp only [if_pos take] at branch ⊢
    exact ⟨_,r0.path.append branch.1.path,hu.jumpNext branch.2,c.reply.finish g (by rw [committed,if_pos take];rfl)⟩
  · simp only [if_neg take] at branch ⊢
    rw [eq] at val
    exact ⟨_,r0.path.append branch.1.path,hu.skipNext branch.2,skip_keeps sp1 (by decide) (by decide),
      c.reply,skip_keeps val (by decide) (by decide)⟩
end Quic.PacketBuild.RISCV64
