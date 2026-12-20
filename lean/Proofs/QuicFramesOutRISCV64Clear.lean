import Proofs.QuicFramesOutRISCV64ClearSites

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

open Quic.StreamFree.Registered (wordAt written)
variable {n : Nat} {flags : UInt64}

def cleared (flags : UInt64) := (flags &&& ~~~512).toBitVec

def clearLog (b : Buffers) : List Event :=
  [⟨address b.entry 460,fetchWidth (address b.entry 460) 460,[(.read,b.connection+72,8)]⟩,
   ⟨address b.entry 464,fetchWidth (address b.entry 464) 464,[]⟩,
   ⟨address b.entry 468,fetchWidth (address b.entry 468) 468,[(.write,b.connection+72,8)]⟩,
   ⟨address b.entry 472,fetchWidth (address b.entry 472) 472,[]⟩]

theorem clearScope (e : Loaded l a) : Scoped .linuxRV a.b (clearLog a.b) := by
  have g := e.geometry
  have rd : reads .linuxRV a.b (a.b.connection+72) 8 := .inl (flagRange g).1
  have wr : writes .linuxRV a.b (a.b.connection+72) 8 := Field.write a.b .linuxRV .flags
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 460)
    (by change 460 + _ ≤ 1012;have := (fw 460).2;omega) (fw 460).1 (singleAccess (x := (.read,a.b.connection+72,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 464)
    (by change 464 + _ ≤ 1012;have := (fw 464).2;omega) (fw 464).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 468)
    (by change 468 + _ ≤ 1012;have := (fw 468).2;omega) (fw 468).1 (singleAccess (x := (.write,a.b.connection+72,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 472)
    (by change 472 + _ ≤ 1012;have := (fw 472).2;omega) (fw 472).1 noAccess) ?_
  exact .empty

theorem clearControl (e : Loaded l a) (h : Active l a s 460 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (dataSlots a))
    (data : wordAt m (a.b.connection+72) = flags.toBitVec) :
    ∃ t, Path engine .linuxRV a.b (clearLog a.b) s t ∧
      Active l a t 970 n ∧
      Installed .linuxRV a.b (written m (a.b.connection+72) (cleared flags)) (bytes a t) (dataSlots a) := by
  have g := e.geometry
  have hit := (flagRange g).1
  have fit := subvalid g.state hit
  have value : guardWord a.b s a = flags.toBitVec :=
    (mappedWord fit rfl).trans ((bank.arenaWord g hit).trans data)
  unfold guardWord at value
  have wr : writes .linuxRV a.b (a.b.connection+72) 8 := Field.write a.b .linuxRV .flags
  have p0 : At (a := a) l s 460 := h.atSite
  have ok : canRead a.b (a.b.connection+72) 8 :=
    ⟨by decide,(flagRange g).2,.inl (flagRange g).1⟩
  have grant : canWrite a.b (a.b.connection+72) 8 := ⟨by decide,(flagRange g).2,wr⟩
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 9) (dst := 5) (by decide +kernel)
    (inst460 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h.connection 72 rfl (a.b.connection+72) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [value] at r0 p1
  let u := regStep l.actualEntry 460 s 5 flags.toBitVec
  change At (a := a) l u 464 at p1
  have h1 : Active l a u 464 n := h.regNext p1 (by decide)
  have flag : HasWord u 5 flags.toBitVec := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_andi e p1 (src := 5) (dst := 5) (by decide +kernel)
    (inst464 u (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ flag 3583 rfl
  let v := regStep l.actualEntry 464 u 5 (cleared flags)
  change At (a := a) l v 468 at p2
  have hv : Active l a v 468 n := h1.regNext p2 (by decide)
  have fresh : HasWord v 5 (cleared flags) := word_set (validReg _ (by decide)) _
  obtain ⟨last,done⟩ := one_store8 e p2 (base := 9) (src := 5) (by decide +kernel)
    (inst468 v (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (a.b.connection+72) hv.connection fresh 72 rfl rfl grant grant.2.1
  let t := storeStep l.actualEntry 468 v (a.physical (a.b.connection+72)) 8 ((cleared flags).setWidth (8*8))
  change At (a := a) l t 472 at done
  have same : bytes a t = written (bytes a s) (a.b.connection+72) (cleared flags) :=
    store_bytes e (s := stage l.actualEntry 468 v) (g.writeValid wr) grant (cleared flags)
  obtain ⟨jump,stop⟩ := one_jal e done (dest := 970) (by decide +kernel)
    (inst472 t (e.controls _ done.frame).2.1) 498 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  refine ⟨_,?_,(hv.storeNext done).jumpNext stop,bank.writeState g hit same⟩
  have first := r0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 460,fetchWidth (address l.actualEntry 460) 460,
    [(.read,reg s .x9+72,8)]⟩] s u at first
  have finish := last.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 468,fetchWidth (address l.actualEntry 468) 468,
    [(.write,reg v .x9+72,8)]⟩] v t at finish
  have src : reg s .x9 = a.b.connection := by
    have eq : s.regs.get? .x9 = some a.b.connection := h.connection
    simp [reg,eq]
  have dst : reg v .x9 = a.b.connection := by
    have eq : v.regs.get? .x9 = some a.b.connection := hv.connection
    simp [reg,eq]
  rw [src] at first
  rw [dst] at finish
  rw [clearLog,e.located.entry]
  exact first.append (r1.path.append (finish.append jump.path))

end Quic.FramesOut.RISCV64
