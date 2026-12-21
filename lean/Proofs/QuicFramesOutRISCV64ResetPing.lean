import Proofs.QuicFramesOutRISCV64PingMaskSites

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

private theorem pingHighMask (e : Loaded l a) (h : At (a := a) l s 946) :
    Runs a [observe (address l.actualEntry 946) 946 s] s
        (regStep l.actualEntry 946 s 31 (-8192)) ∧
      At (a := a) l (regStep l.actualEntry 946 s 31 (-8192)) 948 := by
  apply one_reg e h (by decide +kernel) (inst946 s (e.controls _ h.frame).2.1)
    (validReg _ (by decide)) _ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  unfold executeLeaf
  have enc : Quic.HeapFree.RISCV64.expand (expand (.C_LUI (62,r 31))) =
      .UTYPE (1048574,r 31,.LUI) := rfl
  rw [enc]
  simp only [execute_UTYPE,run_bind,run_pure]
  erw [xregWrite _ 31 (validReg _ (by decide)) _]
  rfl

def maskedPing (flags : UInt64) := (flags &&& ~~~8192).toBitVec

def clearPendingPingLog (b : Buffers) : List Event :=
  [⟨address b.entry 942,fetchWidth (address b.entry 942) 942,[(.read,b.connection+72,8)]⟩,
   ⟨address b.entry 946,fetchWidth (address b.entry 946) 946,[]⟩,
   ⟨address b.entry 948,fetchWidth (address b.entry 948) 948,[]⟩,
   ⟨address b.entry 950,fetchWidth (address b.entry 950) 950,[]⟩,
   ⟨address b.entry 954,fetchWidth (address b.entry 954) 954,[(.write,b.connection+72,8)]⟩]

theorem clearPendingPingScope (e : Loaded l a) : Scoped .linuxRV a.b (clearPendingPingLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 942)
    (by change 942 + _ ≤ 1012;have := (fw 942).2;omega) (fw 942).1 (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads .linuxRV a.b (a.b.connection+72) 8 from .inl (Field.valid g .flags)))) ?_
  refine Scoped.cons (g.observed (d := 946)
    (by change 946 + _ ≤ 1012;have := (fw 946).2;omega) (fw 946).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 948)
    (by change 948 + _ ≤ 1012;have := (fw 948).2;omega) (fw 948).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 950)
    (by change 950 + _ ≤ 1012;have := (fw 950).2;omega) (fw 950).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 954)
    (by change 954 + _ ≤ 1012;have := (fw 954).2;omega) (fw 954).1 (singleAccess
      (x := (.write,a.b.connection+72,8)) (Field.write a.b .linuxRV .flags))) ?_
  exact .empty

theorem clearPendingPingControl (e : Loaded l a) (h : Active l a s 942 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (dataSlots a))
    (data : wordAt m (a.b.connection+72) = flags.toBitVec) :
    ∃ t, Path engine .linuxRV a.b (clearPendingPingLog a.b) s t ∧
      Active l a t 958 n ∧
      Installed .linuxRV a.b (written m (a.b.connection+72) (maskedPing flags)) (bytes a t) (dataSlots a) := by
  have g := e.geometry
  have hit := (Field.valid g .flags)
  have fit := subvalid g.state hit
  have value : mappedBytes (mapping a s) (a.b.connection+72) 8 = flags.toBitVec :=
    (mappedWord fit rfl).trans ((bank.arenaWord g hit).trans data)
  have wr : writes .linuxRV a.b (a.b.connection+72) 8 := Field.write a.b .linuxRV .flags
  have p0 : At (a := a) l s 942 := h.atSite
  have ok : canRead a.b (a.b.connection+72) 8 :=
    ⟨by decide,(Field.aligned g .flags),.inl (Field.valid g .flags)⟩
  have grant : canWrite a.b (a.b.connection+72) 8 := ⟨by decide,(Field.aligned g .flags),wr⟩
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 9) (dst := 5) (by decide +kernel)
    (inst942 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h.connection 72 rfl (a.b.connection+72) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [value] at r0 p1
  let u := regStep l.actualEntry 942 s 5 flags.toBitVec
  change At (a := a) l u 946 at p1
  have h1 : Active l a u 946 n := h.regNext p1 (by decide)
  have flag : HasWord u 5 flags.toBitVec := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := pingHighMask e p1
  let x := regStep l.actualEntry 946 u 31 (-8192)
  have h2 : Active l a x 948 n := h1.regNext p2 (by decide)
  have hi : HasWord x 31 (-8192) := word_set (validReg _ (by decide)) _
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 31) (dst := 31) (by decide +kernel)
    (inst948 x (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ hi (-1#12) rfl
  let y := regStep l.actualEntry 948 x 31 (-8193)
  change At (a := a) l y 950 at p3
  have h3 : Active l a y 950 n := h2.regNext p3 (by decide)
  have mask : HasWord y 31 (-8193) := word_set (validReg _ (by decide)) _
  have old : HasWord y 5 flags.toBitVec := by
    have mid : HasWord x 5 flags.toBitVec := flag.regKeep (by decide)
    exact mid.regKeep (by decide)
  obtain ⟨r3,p4⟩ := one_and e p3 (lhs := 5) (rhs := 31) (dst := 5) (by decide +kernel)
    (inst950 y (e.controls _ p3.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ old mask rfl
  let v := regStep l.actualEntry 950 y 5 (maskedPing flags)
  change At (a := a) l v 954 at p4
  have hv : Active l a v 954 n := h3.regNext p4 (by decide)
  have fresh : HasWord v 5 (maskedPing flags) := word_set (validReg _ (by decide)) _
  obtain ⟨last,done⟩ := one_store8 e p4 (base := 9) (src := 5) (by decide +kernel)
    (inst954 v (e.controls _ p4.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (a.b.connection+72) hv.connection fresh 72 rfl rfl grant grant.2.1
  let t := storeStep l.actualEntry 954 v (a.physical (a.b.connection+72)) 8 ((maskedPing flags).setWidth (8*8))
  change At (a := a) l t 958 at done
  have same : bytes a t = written (bytes a s) (a.b.connection+72) (maskedPing flags) :=
    store_bytes e (s := stage l.actualEntry 954 v) (g.writeValid wr) grant (maskedPing flags)
  refine ⟨t,?_,hv.storeNext done,bank.writeState g hit same⟩
  have first := r0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 942,fetchWidth (address l.actualEntry 942) 942,
    [(.read,reg s .x9+72,8)]⟩] s u at first
  have finish := last.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 954,fetchWidth (address l.actualEntry 954) 954,
    [(.write,reg v .x9+72,8)]⟩] v t at finish
  have src : reg s .x9 = a.b.connection := by
    have eq : s.regs.get? .x9 = some a.b.connection := h.connection
    simp [reg,eq]
  have dst : reg v .x9 = a.b.connection := by
    have eq : v.regs.get? .x9 = some a.b.connection := hv.connection
    simp [reg,eq]
  rw [src] at first
  rw [dst] at finish
  rw [clearPendingPingLog,e.located.entry]
  exact first.append (r1.path.append (r2.path.append (r3.path.append finish)))

def maskedProbe (flags : UInt64) := (flags &&& ~~~8).toBitVec

def clearProbeLog (b : Buffers) : List Event :=
  [⟨address b.entry 958,fetchWidth (address b.entry 958) 958,[(.read,b.sprec,8)]⟩,
   ⟨address b.entry 962,fetchWidth (address b.entry 962) 962,[]⟩,
   ⟨address b.entry 966,fetchWidth (address b.entry 966) 966,[(.write,b.sprec,8)]⟩]

theorem clearProbeScope (e : Loaded l a) : Scoped .linuxRV a.b (clearProbeLog a.b) := by
  have g := e.geometry
  have rd : reads .linuxRV a.b (a.b.sprec) 8 := .inl (Field.valid g .keys)
  have wr : writes .linuxRV a.b (a.b.sprec) 8 := Field.write a.b .linuxRV .keys
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 958)
    (by change 958 + _ ≤ 1012;have := (fw 958).2;omega) (fw 958).1 (singleAccess (x := (.read,a.b.sprec,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 962)
    (by change 962 + _ ≤ 1012;have := (fw 962).2;omega) (fw 962).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 966)
    (by change 966 + _ ≤ 1012;have := (fw 966).2;omega) (fw 966).1 (singleAccess (x := (.write,a.b.sprec,8)) wr)) ?_
  exact .empty

theorem clearProbeControl (e : Loaded l a) (h : Active l a s 958 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (dataSlots a))
    (data : wordAt m (a.b.sprec) = flags.toBitVec) :
    ∃ t, Path engine .linuxRV a.b (clearProbeLog a.b) s t ∧
      Active l a t 970 n ∧
      Installed .linuxRV a.b (written m (a.b.sprec) (maskedProbe flags)) (bytes a t) (dataSlots a) := by
  have g := e.geometry
  have hit := (Field.valid g .keys)
  have fit := subvalid g.state hit
  have value : mappedBytes (mapping a s) a.b.sprec 8 = flags.toBitVec :=
    (mappedWord fit rfl).trans ((bank.arenaWord g hit).trans data)
  have wr : writes .linuxRV a.b (a.b.sprec) 8 := Field.write a.b .linuxRV .keys
  have p0 : At (a := a) l s 958 := h.atSite
  have ok : canRead a.b (a.b.sprec) 8 :=
    ⟨by decide,(Field.aligned g .keys),.inl (Field.valid g .keys)⟩
  have grant : canWrite a.b (a.b.sprec) 8 := ⟨by decide,(Field.aligned g .keys),wr⟩
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 24) (dst := 5) (by decide +kernel)
    (inst958 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h.sprec 0 rfl (a.b.sprec) (by simp;rfl) ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [value] at r0 p1
  let u := regStep l.actualEntry 958 s 5 flags.toBitVec
  change At (a := a) l u 962 at p1
  have h1 : Active l a u 962 n := h.regNext p1 (by decide)
  have flag : HasWord u 5 flags.toBitVec := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_andi e p1 (src := 5) (dst := 5) (by decide +kernel)
    (inst962 u (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ flag 4087 rfl
  let v := regStep l.actualEntry 962 u 5 (maskedProbe flags)
  change At (a := a) l v 966 at p2
  have hv : Active l a v 966 n := h1.regNext p2 (by decide)
  have fresh : HasWord v 5 (maskedProbe flags) := word_set (validReg _ (by decide)) _
  obtain ⟨last,done⟩ := one_store8 e p2 (base := 24) (src := 5) (by decide +kernel)
    (inst966 v (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (a.b.sprec) hv.sprec fresh 0 rfl (by simp;rfl) grant grant.2.1
  let t := storeStep l.actualEntry 966 v (a.physical (a.b.sprec)) 8 ((maskedProbe flags).setWidth (8*8))
  change At (a := a) l t 970 at done
  have same : bytes a t = written (bytes a s) (a.b.sprec) (maskedProbe flags) :=
    store_bytes e (s := stage l.actualEntry 966 v) (g.writeValid wr) grant (maskedProbe flags)
  refine ⟨t,?_,hv.storeNext done,bank.writeState g hit same⟩
  have first := r0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 958,fetchWidth (address l.actualEntry 958) 958,
    [(.read,reg s .x24,8)]⟩] s u at first
  have finish := last.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 966,fetchWidth (address l.actualEntry 966) 966,
    [(.write,reg v .x24,8)]⟩] v t at finish
  have src : reg s .x24 = a.b.sprec := by
    have eq : s.regs.get? .x24 = some a.b.sprec := h.sprec
    simp [reg,eq]
  have dst : reg v .x24 = a.b.sprec := by
    have eq : v.regs.get? .x24 = some a.b.sprec := hv.sprec
    simp [reg,eq]
  rw [src] at first
  rw [dst] at finish
  rw [clearProbeLog,e.located.entry]
  exact first.append (r1.path.append finish)

end Quic.FramesOut.RISCV64
