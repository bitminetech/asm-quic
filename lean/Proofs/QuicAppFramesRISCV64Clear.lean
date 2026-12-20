import Proofs.QuicAppFramesRISCV64StoreNext
import Proofs.QuicAppFramesClear
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesRISCV64GateImage
import Proofs.QuicAppFramesRISCV64ClearSites

noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {flags : UInt64} {m : Bytes} {n : Nat}
open Quic.Put24.Contract (Profile)

open Quic.StreamFree.Registered (wordAt)

private theorem highMask (e : Loaded l a) (h : At (a := a) l s 240) :
    Runs a [observe (address l.actualEntry 240) 240 s] s
        (regStep l.actualEntry 240 s 31 (-16384)) ∧
      At (a := a) l (regStep l.actualEntry 240 s 31 (-16384)) 242 := by
  apply one_reg e h (by decide +kernel) (inst240 s (e.controls _ h.frame).2.1)
    (validReg _ (by decide)) _ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  unfold executeLeaf
  have enc : Quic.HeapFree.RISCV64.expand (expand (.C_LUI (60,r 31))) =
      .UTYPE (1048572,r 31,.LUI) := rfl
  rw [enc]
  simp only [execute_UTYPE,run_bind,run_pure]
  erw [xregWrite _ 31 (validReg _ (by decide)) _]
  rfl

def clearPC : Flagged → Nat
  | .done => 116
  | .response => 236
  | .data => 470
  | .streams => 598

def afterClear : Flagged → Nat
  | .done => 128
  | .response => 252
  | .data => 482
  | .streams => 610

def clearLog (b : Buffers) : Flagged → List Event
  | .done =>
    [⟨address b.entry 116,fetchWidth (address b.entry 116) 116,[(.read,b.connection+72,8)]⟩,
     ⟨address b.entry 120,fetchWidth (address b.entry 120) 120,[]⟩,
     ⟨address b.entry 124,fetchWidth (address b.entry 124) 124,[(.write,b.connection+72,8)]⟩]
  | .response =>
    [⟨address b.entry 236,fetchWidth (address b.entry 236) 236,[(.read,b.connection+72,8)]⟩,
     ⟨address b.entry 240,fetchWidth (address b.entry 240) 240,[]⟩,
     ⟨address b.entry 242,fetchWidth (address b.entry 242) 242,[]⟩,
     ⟨address b.entry 244,fetchWidth (address b.entry 244) 244,[]⟩,
     ⟨address b.entry 248,fetchWidth (address b.entry 248) 248,[(.write,b.connection+72,8)]⟩]
  | .data =>
    [⟨address b.entry 470,fetchWidth (address b.entry 470) 470,[(.read,b.connection+72,8)]⟩,
     ⟨address b.entry 474,fetchWidth (address b.entry 474) 474,[]⟩,
     ⟨address b.entry 478,fetchWidth (address b.entry 478) 478,[(.write,b.connection+72,8)]⟩]
  | .streams =>
    [⟨address b.entry 598,fetchWidth (address b.entry 598) 598,[(.read,b.connection+72,8)]⟩,
     ⟨address b.entry 602,fetchWidth (address b.entry 602) 602,[]⟩,
     ⟨address b.entry 606,fetchWidth (address b.entry 606) 606,[(.write,b.connection+72,8)]⟩]

theorem clearScope (e : Loaded l a) (c : Flagged) : Scoped .linuxRV a.b (clearLog a.b c) := by
  have g := e.geometry
  have rd : reads .linuxRV a.b (a.b.connection+72) 8 := .inl g.flagRange.1
  have wr := flagWrite .linuxRV a.b
  have fw (d : Nat) : 0 < fetchWidth (address a.b.entry d) d ∧ fetchWidth (address a.b.entry d) d ≤ 4 := by
    unfold fetchWidth;split <;> decide
  have bound (v : Nat) (hv : v ≤ 750) : v + fetchWidth (address a.b.entry v) v ≤ (a.b.code .linuxRV).size := by
    change _ ≤ 774
    have := (fw v).2
    omega
  cases c
  · refine Scoped.cons (g.observed (d := 116) (bound _ (by decide)) (fw _).1
      (singleAccess (x := (.read,a.b.connection+72,8)) rd)) ?_
    refine Scoped.cons (g.observed (d := 120) (bound _ (by decide)) (fw _).1
      noAccess) ?_
    refine Scoped.cons (g.observed (d := 124) (bound _ (by decide)) (fw _).1
      (singleAccess (x := (.write,a.b.connection+72,8)) wr)) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 236) (bound _ (by decide)) (fw _).1
      (singleAccess (x := (.read,a.b.connection+72,8)) rd)) ?_
    refine Scoped.cons (g.observed (d := 240) (bound _ (by decide)) (fw _).1
      noAccess) ?_
    refine Scoped.cons (g.observed (d := 242) (bound _ (by decide)) (fw _).1
      noAccess) ?_
    refine Scoped.cons (g.observed (d := 244) (bound _ (by decide)) (fw _).1
      noAccess) ?_
    refine Scoped.cons (g.observed (d := 248) (bound _ (by decide)) (fw _).1
      (singleAccess (x := (.write,a.b.connection+72,8)) wr)) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 470) (bound _ (by decide)) (fw _).1
      (singleAccess (x := (.read,a.b.connection+72,8)) rd)) ?_
    refine Scoped.cons (g.observed (d := 474) (bound _ (by decide)) (fw _).1
      noAccess) ?_
    refine Scoped.cons (g.observed (d := 478) (bound _ (by decide)) (fw _).1
      (singleAccess (x := (.write,a.b.connection+72,8)) wr)) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 598) (bound _ (by decide)) (fw _).1
      (singleAccess (x := (.read,a.b.connection+72,8)) rd)) ?_
    refine Scoped.cons (g.observed (d := 602) (bound _ (by decide)) (fw _).1
      noAccess) ?_
    refine Scoped.cons (g.observed (d := 606) (bound _ (by decide)) (fw _).1
      (singleAccess (x := (.write,a.b.connection+72,8)) wr)) ?_
    exact .empty

theorem currentFlags (e : Loaded l a)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a))
    (data : wordAt m (a.b.connection+72) = flags.toBitVec) :
    guardWord a.b s a = flags.toBitVec := by
  have valid := subvalid e.geometry.state e.geometry.flagRange.1
  exact (mappedWord valid rfl).trans (bank.flagValue e.geometry data)

theorem clearControl (e : Loaded l a) (c : Flagged) (h : Active l a s (clearPC c) n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a))
    (data : wordAt m (a.b.connection+72) = flags.toBitVec) :
    ∃ t, Path engine .linuxRV a.b (clearLog a.b c) s t ∧
      Active l a t (afterClear c) n ∧
      Installed .linuxRV a.b (clearFlags a.b c flags m) (bytes a t) (controlSlots a) := by
  have g := e.geometry
  have value := currentFlags e bank data
  unfold guardWord at value
  have wr := flagWrite .linuxRV a.b
  cases c
  · have p0 : At (a := a) l s 116 := h.atSite
    have ok : canRead a.b (a.b.connection+72) 8 :=
      ⟨by decide,g.flagRange.2,.inl g.flagRange.1⟩
    have grant : canWrite a.b (a.b.connection+72) 8 := ⟨by decide,g.flagRange.2,wr⟩
    obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 9) (dst := 5) (by decide +kernel)
      (inst116 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      _ h.connection 72 rfl (a.b.connection+72) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
    rw [value] at r0 p1
    let u := regStep l.actualEntry 116 s 5 flags.toBitVec
    change At (a := a) l u 120 at p1
    have h1 : Active l a u 120 n := h.regNext p1 (by decide)
    have flag : HasWord u 5 flags.toBitVec := word_set (validReg _ (by decide)) _
    obtain ⟨r1,p2⟩ := one_andi e p1 (src := 5) (dst := 5) (by decide +kernel)
      (inst120 u (e.controls _ p1.frame).2.2)
      (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ flag 4031 rfl
    let v := regStep l.actualEntry 120 u 5 (clearValue .done flags)
    change At (a := a) l v 124 at p2
    have hv : Active l a v 124 n := h1.regNext p2 (by decide)
    have fresh : HasWord v 5 (clearValue .done flags) := word_set (validReg _ (by decide)) _
    obtain ⟨last,done⟩ := one_store8 e p2 (base := 9) (src := 5) (by decide +kernel)
      (inst124 v (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
      _ _ (a.b.connection+72) hv.connection fresh 72 rfl rfl grant grant.2.1
    let t := storeStep l.actualEntry 124 v (a.physical (a.b.connection+72)) 8 ((clearValue .done flags).setWidth (8*8))
    change At (a := a) l t 128 at done
    have same : bytes a t = clearFlags a.b .done flags (bytes a s) :=
      store_bytes e (s := stage l.actualEntry 124 v) (g.writeValid wr) grant (clearValue .done flags)
    refine ⟨t,?_,hv.storeNext done,bank.cleared g same⟩
    have first := r0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 116,fetchWidth (address l.actualEntry 116) 116,
      [(.read,reg s .x9+72,8)]⟩] s u at first
    have finish := last.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 124,fetchWidth (address l.actualEntry 124) 124,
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
    exact first.append (r1.path.append finish)
  · have p0 : At (a := a) l s 236 := h.atSite
    have ok : canRead a.b (a.b.connection+72) 8 :=
      ⟨by decide,g.flagRange.2,.inl g.flagRange.1⟩
    have grant : canWrite a.b (a.b.connection+72) 8 := ⟨by decide,g.flagRange.2,wr⟩
    obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 9) (dst := 5) (by decide +kernel)
      (inst236 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      _ h.connection 72 rfl (a.b.connection+72) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
    rw [value] at r0 p1
    let u := regStep l.actualEntry 236 s 5 flags.toBitVec
    change At (a := a) l u 240 at p1
    have h1 : Active l a u 240 n := h.regNext p1 (by decide)
    have flag : HasWord u 5 flags.toBitVec := word_set (validReg _ (by decide)) _
    obtain ⟨r1,p2⟩ := highMask e p1
    let x := regStep l.actualEntry 240 u 31 (-16384)
    have h2 : Active l a x 242 n := h1.regNext p2 (by decide)
    have hi : HasWord x 31 (-16384) := word_set (validReg _ (by decide)) _
    obtain ⟨r2,p3⟩ := one_addi e p2 (src := 31) (dst := 31) (by decide +kernel)
      (inst242 x (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ hi (-1#12) rfl
    let y := regStep l.actualEntry 242 x 31 (-16385)
    change At (a := a) l y 244 at p3
    have h3 : Active l a y 244 n := h2.regNext p3 (by decide)
    have mask : HasWord y 31 (-16385) := word_set (validReg _ (by decide)) _
    have old : HasWord y 5 flags.toBitVec := by
      have mid : HasWord x 5 flags.toBitVec := flag.regKeep (by decide)
      exact mid.regKeep (by decide)
    obtain ⟨r3,p4⟩ := one_and e p3 (lhs := 5) (rhs := 31) (dst := 5) (by decide +kernel)
      (inst244 y (e.controls _ p3.frame).2.2)
      (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ old mask rfl
    let v := regStep l.actualEntry 244 y 5 (clearValue .response flags)
    change At (a := a) l v 248 at p4
    have hv : Active l a v 248 n := h3.regNext p4 (by decide)
    have fresh : HasWord v 5 (clearValue .response flags) := word_set (validReg _ (by decide)) _
    obtain ⟨last,done⟩ := one_store8 e p4 (base := 9) (src := 5) (by decide +kernel)
      (inst248 v (e.controls _ p4.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
      _ _ (a.b.connection+72) hv.connection fresh 72 rfl rfl grant grant.2.1
    let t := storeStep l.actualEntry 248 v (a.physical (a.b.connection+72)) 8 ((clearValue .response flags).setWidth (8*8))
    change At (a := a) l t 252 at done
    have same : bytes a t = clearFlags a.b .response flags (bytes a s) :=
      store_bytes e (s := stage l.actualEntry 248 v) (g.writeValid wr) grant (clearValue .response flags)
    refine ⟨t,?_,hv.storeNext done,bank.cleared g same⟩
    have first := r0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 236,fetchWidth (address l.actualEntry 236) 236,
      [(.read,reg s .x9+72,8)]⟩] s u at first
    have finish := last.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 248,fetchWidth (address l.actualEntry 248) 248,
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
    exact first.append (r1.path.append (r2.path.append (r3.path.append finish)))
  · have p0 : At (a := a) l s 470 := h.atSite
    have ok : canRead a.b (a.b.connection+72) 8 :=
      ⟨by decide,g.flagRange.2,.inl g.flagRange.1⟩
    have grant : canWrite a.b (a.b.connection+72) 8 := ⟨by decide,g.flagRange.2,wr⟩
    obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 9) (dst := 5) (by decide +kernel)
      (inst470 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      _ h.connection 72 rfl (a.b.connection+72) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
    rw [value] at r0 p1
    let u := regStep l.actualEntry 470 s 5 flags.toBitVec
    change At (a := a) l u 474 at p1
    have h1 : Active l a u 474 n := h.regNext p1 (by decide)
    have flag : HasWord u 5 flags.toBitVec := word_set (validReg _ (by decide)) _
    obtain ⟨r1,p2⟩ := one_andi e p1 (src := 5) (dst := 5) (by decide +kernel)
      (inst474 u (e.controls _ p1.frame).2.2)
      (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ flag 3967 rfl
    let v := regStep l.actualEntry 474 u 5 (clearValue .data flags)
    change At (a := a) l v 478 at p2
    have hv : Active l a v 478 n := h1.regNext p2 (by decide)
    have fresh : HasWord v 5 (clearValue .data flags) := word_set (validReg _ (by decide)) _
    obtain ⟨last,done⟩ := one_store8 e p2 (base := 9) (src := 5) (by decide +kernel)
      (inst478 v (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
      _ _ (a.b.connection+72) hv.connection fresh 72 rfl rfl grant grant.2.1
    let t := storeStep l.actualEntry 478 v (a.physical (a.b.connection+72)) 8 ((clearValue .data flags).setWidth (8*8))
    change At (a := a) l t 482 at done
    have same : bytes a t = clearFlags a.b .data flags (bytes a s) :=
      store_bytes e (s := stage l.actualEntry 478 v) (g.writeValid wr) grant (clearValue .data flags)
    refine ⟨t,?_,hv.storeNext done,bank.cleared g same⟩
    have first := r0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 470,fetchWidth (address l.actualEntry 470) 470,
      [(.read,reg s .x9+72,8)]⟩] s u at first
    have finish := last.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 478,fetchWidth (address l.actualEntry 478) 478,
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
    exact first.append (r1.path.append finish)
  · have p0 : At (a := a) l s 598 := h.atSite
    have ok : canRead a.b (a.b.connection+72) 8 :=
      ⟨by decide,g.flagRange.2,.inl g.flagRange.1⟩
    have grant : canWrite a.b (a.b.connection+72) 8 := ⟨by decide,g.flagRange.2,wr⟩
    obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 9) (dst := 5) (by decide +kernel)
      (inst598 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      _ h.connection 72 rfl (a.b.connection+72) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
    rw [value] at r0 p1
    let u := regStep l.actualEntry 598 s 5 flags.toBitVec
    change At (a := a) l u 602 at p1
    have h1 : Active l a u 602 n := h.regNext p1 (by decide)
    have flag : HasWord u 5 flags.toBitVec := word_set (validReg _ (by decide)) _
    obtain ⟨r1,p2⟩ := one_andi e p1 (src := 5) (dst := 5) (by decide +kernel)
      (inst602 u (e.controls _ p1.frame).2.2)
      (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ flag 3839 rfl
    let v := regStep l.actualEntry 602 u 5 (clearValue .streams flags)
    change At (a := a) l v 606 at p2
    have hv : Active l a v 606 n := h1.regNext p2 (by decide)
    have fresh : HasWord v 5 (clearValue .streams flags) := word_set (validReg _ (by decide)) _
    obtain ⟨last,done⟩ := one_store8 e p2 (base := 9) (src := 5) (by decide +kernel)
      (inst606 v (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
      _ _ (a.b.connection+72) hv.connection fresh 72 rfl rfl grant grant.2.1
    let t := storeStep l.actualEntry 606 v (a.physical (a.b.connection+72)) 8 ((clearValue .streams flags).setWidth (8*8))
    change At (a := a) l t 610 at done
    have same : bytes a t = clearFlags a.b .streams flags (bytes a s) :=
      store_bytes e (s := stage l.actualEntry 606 v) (g.writeValid wr) grant (clearValue .streams flags)
    refine ⟨t,?_,hv.storeNext done,bank.cleared g same⟩
    have first := r0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 598,fetchWidth (address l.actualEntry 598) 598,
      [(.read,reg s .x9+72,8)]⟩] s u at first
    have finish := last.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 606,fetchWidth (address l.actualEntry 606) 606,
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
    exact first.append (r1.path.append finish)

end Quic.AppFrames.RISCV64
