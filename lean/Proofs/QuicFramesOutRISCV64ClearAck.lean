import Proofs.QuicFramesOutRISCV64AckTest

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

def maskedKeys (flags : UInt64) := (flags &&& ~~~16).toBitVec

def clearAckLog (b : Buffers) : List Event :=
  [⟨address b.entry 192,fetchWidth (address b.entry 192) 192,[(.read,b.sprec,8)]⟩,
   ⟨address b.entry 196,fetchWidth (address b.entry 196) 196,[]⟩,
   ⟨address b.entry 200,fetchWidth (address b.entry 200) 200,[(.write,b.sprec,8)]⟩,
   ⟨address b.entry 204,fetchWidth (address b.entry 204) 204,[]⟩]

theorem clearAckScope (e : Loaded l a) : Scoped .linuxRV a.b (clearAckLog a.b) := by
  have g := e.geometry
  have rd : reads .linuxRV a.b (a.b.sprec) 8 := .inl (Field.valid g .keys)
  have wr : writes .linuxRV a.b (a.b.sprec) 8 := Field.write a.b .linuxRV .keys
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 192)
    (by change 192 + _ ≤ 1012;have := (fw 192).2;omega) (fw 192).1 (singleAccess (x := (.read,a.b.sprec,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 196)
    (by change 196 + _ ≤ 1012;have := (fw 196).2;omega) (fw 196).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 200)
    (by change 200 + _ ≤ 1012;have := (fw 200).2;omega) (fw 200).1 (singleAccess (x := (.write,a.b.sprec,8)) wr)) ?_
  refine Scoped.cons (g.observed (d := 204)
    (by change 204 + _ ≤ 1012;have := (fw 204).2;omega) (fw 204).1 noAccess) ?_
  exact .empty

theorem clearAckControl (e : Loaded l a) (h : Active l a s 192 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (dataSlots a))
    (data : wordAt m (a.b.sprec) = flags.toBitVec) :
    ∃ t, Path engine .linuxRV a.b (clearAckLog a.b) s t ∧
      Active l a t 474 n ∧
      Installed .linuxRV a.b (written m (a.b.sprec) (maskedKeys flags)) (bytes a t) (dataSlots a) := by
  have g := e.geometry
  have hit := (Field.valid g .keys)
  have fit := subvalid g.state hit
  have value : mappedBytes (mapping a s) a.b.sprec 8 = flags.toBitVec :=
    (mappedWord fit rfl).trans ((bank.arenaWord g hit).trans data)
  have wr : writes .linuxRV a.b (a.b.sprec) 8 := Field.write a.b .linuxRV .keys
  have p0 : At (a := a) l s 192 := h.atSite
  have ok : canRead a.b (a.b.sprec) 8 :=
    ⟨by decide,(Field.aligned g .keys),.inl (Field.valid g .keys)⟩
  have grant : canWrite a.b (a.b.sprec) 8 := ⟨by decide,(Field.aligned g .keys),wr⟩
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 24) (dst := 5) (by decide +kernel)
    (inst192 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h.sprec 0 rfl (a.b.sprec) (by simp;rfl) ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [value] at r0 p1
  let u := regStep l.actualEntry 192 s 5 flags.toBitVec
  change At (a := a) l u 196 at p1
  have h1 : Active l a u 196 n := h.regNext p1 (by decide)
  have flag : HasWord u 5 flags.toBitVec := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_andi e p1 (src := 5) (dst := 5) (by decide +kernel)
    (inst196 u (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ flag 4079 rfl
  let v := regStep l.actualEntry 196 u 5 (maskedKeys flags)
  change At (a := a) l v 200 at p2
  have hv : Active l a v 200 n := h1.regNext p2 (by decide)
  have fresh : HasWord v 5 (maskedKeys flags) := word_set (validReg _ (by decide)) _
  obtain ⟨last,done⟩ := one_store8 e p2 (base := 24) (src := 5) (by decide +kernel)
    (inst200 v (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (a.b.sprec) hv.sprec fresh 0 rfl (by simp;rfl) grant grant.2.1
  let t := storeStep l.actualEntry 200 v (a.physical (a.b.sprec)) 8 ((maskedKeys flags).setWidth (8*8))
  change At (a := a) l t 204 at done
  have same : bytes a t = written (bytes a s) (a.b.sprec) (maskedKeys flags) :=
    store_bytes e (s := stage l.actualEntry 200 v) (g.writeValid wr) grant (maskedKeys flags)
  obtain ⟨jump,stop⟩ := one_jal e done (dest := 474) (by decide +kernel)
    (inst204 t (e.controls _ done.frame).2.1) 270 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  refine ⟨_,?_,(hv.storeNext done).jumpNext stop,bank.writeState g hit same⟩
  have first := r0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 192,fetchWidth (address l.actualEntry 192) 192,
    [(.read,reg s .x24,8)]⟩] s u at first
  have finish := last.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 200,fetchWidth (address l.actualEntry 200) 200,
    [(.write,reg v .x24,8)]⟩] v t at finish
  have src : reg s .x24 = a.b.sprec := by
    have eq : s.regs.get? .x24 = some a.b.sprec := h.sprec
    simp [reg,eq]
  have dst : reg v .x24 = a.b.sprec := by
    have eq : v.regs.get? .x24 = some a.b.sprec := hv.sprec
    simp [reg,eq]
  rw [src] at first
  rw [dst] at finish
  rw [clearAckLog,e.located.entry]
  exact first.append (r1.path.append (finish.append jump.path))

end Quic.FramesOut.RISCV64
