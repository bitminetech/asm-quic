import Proofs.QuicStreamOutClear
import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutRISCV64GateImage
import Proofs.QuicStreamOutRISCV64ClearSites

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamOut.Registered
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

private theorem highMask (e : Loaded l a) (h : At (a := a) l s 626) :
    Runs a [observe (address l.actualEntry 626) 626 s] s
        (regStep l.actualEntry 626 s 31 (-4096)) ∧
      At (a := a) l (regStep l.actualEntry 626 s 31 (-4096)) 628 := by
  apply one_reg e h (by decide +kernel) (inst626 s (e.controls _ h.frame).2.1)
    (validReg _ (by decide)) _ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  unfold executeLeaf
  have enc : Quic.HeapFree.RISCV64.expand (expand (.C_LUI (63,r 31))) =
      .UTYPE (1048575,r 31,.LUI) := rfl
  rw [enc]
  simp only [execute_UTYPE,run_bind,run_pure]
  erw [xregWrite _ 31 (validReg _ (by decide)) _]
  rfl

theorem Active.storeNext {i j n : Nat} {s : RAMMachine} {base p : Address}
    {off width : Nat} {data : BitVec (8*width)}
    (h : Active l a s i n)
    (next : At (a := a) l (storeStep base off s p width data) j) :
    Active l a (storeStep base off s p width data) j n :=
  ⟨next,h.sp.storeKeep,
    h.arena.storeKeep,
    h.packet.storeKeep,
    h.stream.storeKeep,
    h.connection.storeKeep,
    h.cursor.storeKeep,
    h.limit.storeKeep,
    h.slot.storeKeep,
    h.report.storeKeep,
    h.space.storeKeep,
    h.start.storeKeep⟩

def clearPC : Control → Nat
  | .reset => 250
  | .stop => 416
  | .credit => 622

def afterClear : Control → Nat
  | .reset => 262
  | .stop => 428
  | .credit => 638

def clearLog (b : Buffers) : Control → List Event
  | .reset =>
    [⟨address b.entry 250,fetchWidth (address b.entry 250) 250,[(.read,b.stream+48,8)]⟩,
     ⟨address b.entry 254,fetchWidth (address b.entry 254) 254,[]⟩,
     ⟨address b.entry 258,fetchWidth (address b.entry 258) 258,[(.write,b.stream+48,8)]⟩]
  | .stop =>
    [⟨address b.entry 416,fetchWidth (address b.entry 416) 416,[(.read,b.stream+48,8)]⟩,
     ⟨address b.entry 420,fetchWidth (address b.entry 420) 420,[]⟩,
     ⟨address b.entry 424,fetchWidth (address b.entry 424) 424,[(.write,b.stream+48,8)]⟩]
  | .credit =>
    [⟨address b.entry 622,fetchWidth (address b.entry 622) 622,[(.read,b.stream+48,8)]⟩,
     ⟨address b.entry 626,fetchWidth (address b.entry 626) 626,[]⟩,
     ⟨address b.entry 628,fetchWidth (address b.entry 628) 628,[]⟩,
     ⟨address b.entry 630,fetchWidth (address b.entry 630) 630,[]⟩,
     ⟨address b.entry 634,fetchWidth (address b.entry 634) 634,[(.write,b.stream+48,8)]⟩]

theorem clearScope (e : Loaded l a) (c : Control) : Scoped .linuxRV a.b (clearLog a.b c) := by
  have g := e.geometry
  have rd : reads .linuxRV a.b (a.b.stream+48) 8 := .inl g.flagRange.1
  have wr := flagWrite .linuxRV a.b
  have fw (d : Nat) : 0 < fetchWidth (address a.b.entry d) d ∧ fetchWidth (address a.b.entry d) d ≤ 4 := by
    unfold fetchWidth;split <;> decide
  have bound (v : Nat) (hv : v ≤ 1000) : v + fetchWidth (address a.b.entry v) v ≤ (a.b.code .linuxRV).size := by
    change _ ≤ 1040
    have := (fw v).2
    omega
  cases c
  · refine Scoped.cons (g.observed (d := 250) (bound _ (by decide)) (fw _).1
      (singleAccess (x := (.read,a.b.stream+48,8)) rd)) ?_
    refine Scoped.cons (g.observed (d := 254) (bound _ (by decide)) (fw _).1
      noAccess) ?_
    refine Scoped.cons (g.observed (d := 258) (bound _ (by decide)) (fw _).1
      (singleAccess (x := (.write,a.b.stream+48,8)) wr)) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 416) (bound _ (by decide)) (fw _).1
      (singleAccess (x := (.read,a.b.stream+48,8)) rd)) ?_
    refine Scoped.cons (g.observed (d := 420) (bound _ (by decide)) (fw _).1
      noAccess) ?_
    refine Scoped.cons (g.observed (d := 424) (bound _ (by decide)) (fw _).1
      (singleAccess (x := (.write,a.b.stream+48,8)) wr)) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 622) (bound _ (by decide)) (fw _).1
      (singleAccess (x := (.read,a.b.stream+48,8)) rd)) ?_
    refine Scoped.cons (g.observed (d := 626) (bound _ (by decide)) (fw _).1
      noAccess) ?_
    refine Scoped.cons (g.observed (d := 628) (bound _ (by decide)) (fw _).1
      noAccess) ?_
    refine Scoped.cons (g.observed (d := 630) (bound _ (by decide)) (fw _).1
      noAccess) ?_
    refine Scoped.cons (g.observed (d := 634) (bound _ (by decide)) (fw _).1
      (singleAccess (x := (.write,a.b.stream+48,8)) wr)) ?_
    exact .empty

theorem currentFlags (e : Loaded l a)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a))
    (data : wordAt m (a.b.stream+48) = flags.toBitVec) :
    guardWord a.b s a = flags.toBitVec := by
  have valid := subvalid e.geometry.state e.geometry.flagRange.1
  exact (mappedWord valid rfl).trans (bank.flagValue e.geometry data)

theorem clearControl (e : Loaded l a) (c : Control) (h : Active l a s (clearPC c) n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a))
    (data : wordAt m (a.b.stream+48) = flags.toBitVec) :
    ∃ t, Path engine .linuxRV a.b (clearLog a.b c) s t ∧
      Active l a t (afterClear c) n ∧
      Installed .linuxRV a.b (clearFlags a.b c flags m) (bytes a t) (controlSlots a) := by
  have g := e.geometry
  have value := currentFlags e bank data
  unfold guardWord at value
  have wr := flagWrite .linuxRV a.b
  cases c
  · have p0 : At (a := a) l s 250 := h.atSite
    have ok : canRead a.b (a.b.stream+48) 8 :=
      ⟨by decide,g.flagRange.2,.inl g.flagRange.1⟩
    have grant : canWrite a.b (a.b.stream+48) 8 := ⟨by decide,g.flagRange.2,wr⟩
    obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 18) (dst := 5) (by decide +kernel)
      (inst250 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      _ h.stream 48 rfl (a.b.stream+48) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
    rw [value] at r0 p1
    let u := regStep l.actualEntry 250 s 5 flags.toBitVec
    change At (a := a) l u 254 at p1
    have h1 : Active l a u 254 n := h.regNext p1 (by decide)
    have flag : HasWord u 5 flags.toBitVec := word_set (validReg _ (by decide)) _
    obtain ⟨r1,p2⟩ := one_andi e p1 (src := 5) (dst := 5) (by decide +kernel)
      (inst254 u (e.controls _ p1.frame).2.2)
      (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ flag 3583 rfl
    let v := regStep l.actualEntry 254 u 5 (clearValue .reset flags)
    change At (a := a) l v 258 at p2
    have hv : Active l a v 258 n := h1.regNext p2 (by decide)
    have fresh : HasWord v 5 (clearValue .reset flags) := word_set (validReg _ (by decide)) _
    obtain ⟨last,done⟩ := one_store8 e p2 (base := 18) (src := 5) (by decide +kernel)
      (inst258 v (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
      _ _ (a.b.stream+48) hv.stream fresh 48 rfl rfl grant grant.2.1
    let t := storeStep l.actualEntry 258 v (a.physical (a.b.stream+48)) 8 ((clearValue .reset flags).setWidth (8*8))
    change At (a := a) l t 262 at done
    have same : bytes a t = clearFlags a.b .reset flags (bytes a s) :=
      store_bytes e (s := stage l.actualEntry 258 v) (g.writeValid wr) grant (clearValue .reset flags)
    refine ⟨t,?_,hv.storeNext done,bank.cleared g same⟩
    have first := r0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 250,fetchWidth (address l.actualEntry 250) 250,
      [(.read,reg s .x18+48,8)]⟩] s u at first
    have finish := last.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 258,fetchWidth (address l.actualEntry 258) 258,
      [(.write,reg v .x18+48,8)]⟩] v t at finish
    have src : reg s .x18 = a.b.stream := by
      have eq : s.regs.get? .x18 = some a.b.stream := h.stream
      simp [reg,eq]
    have dst : reg v .x18 = a.b.stream := by
      have eq : v.regs.get? .x18 = some a.b.stream := hv.stream
      simp [reg,eq]
    rw [src] at first
    rw [dst] at finish
    rw [clearLog,e.located.entry]
    exact first.append (r1.path.append finish)
  · have p0 : At (a := a) l s 416 := h.atSite
    have ok : canRead a.b (a.b.stream+48) 8 :=
      ⟨by decide,g.flagRange.2,.inl g.flagRange.1⟩
    have grant : canWrite a.b (a.b.stream+48) 8 := ⟨by decide,g.flagRange.2,wr⟩
    obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 18) (dst := 5) (by decide +kernel)
      (inst416 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      _ h.stream 48 rfl (a.b.stream+48) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
    rw [value] at r0 p1
    let u := regStep l.actualEntry 416 s 5 flags.toBitVec
    change At (a := a) l u 420 at p1
    have h1 : Active l a u 420 n := h.regNext p1 (by decide)
    have flag : HasWord u 5 flags.toBitVec := word_set (validReg _ (by decide)) _
    obtain ⟨r1,p2⟩ := one_andi e p1 (src := 5) (dst := 5) (by decide +kernel)
      (inst420 u (e.controls _ p1.frame).2.2)
      (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ flag 3071 rfl
    let v := regStep l.actualEntry 420 u 5 (clearValue .stop flags)
    change At (a := a) l v 424 at p2
    have hv : Active l a v 424 n := h1.regNext p2 (by decide)
    have fresh : HasWord v 5 (clearValue .stop flags) := word_set (validReg _ (by decide)) _
    obtain ⟨last,done⟩ := one_store8 e p2 (base := 18) (src := 5) (by decide +kernel)
      (inst424 v (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
      _ _ (a.b.stream+48) hv.stream fresh 48 rfl rfl grant grant.2.1
    let t := storeStep l.actualEntry 424 v (a.physical (a.b.stream+48)) 8 ((clearValue .stop flags).setWidth (8*8))
    change At (a := a) l t 428 at done
    have same : bytes a t = clearFlags a.b .stop flags (bytes a s) :=
      store_bytes e (s := stage l.actualEntry 424 v) (g.writeValid wr) grant (clearValue .stop flags)
    refine ⟨t,?_,hv.storeNext done,bank.cleared g same⟩
    have first := r0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 416,fetchWidth (address l.actualEntry 416) 416,
      [(.read,reg s .x18+48,8)]⟩] s u at first
    have finish := last.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 424,fetchWidth (address l.actualEntry 424) 424,
      [(.write,reg v .x18+48,8)]⟩] v t at finish
    have src : reg s .x18 = a.b.stream := by
      have eq : s.regs.get? .x18 = some a.b.stream := h.stream
      simp [reg,eq]
    have dst : reg v .x18 = a.b.stream := by
      have eq : v.regs.get? .x18 = some a.b.stream := hv.stream
      simp [reg,eq]
    rw [src] at first
    rw [dst] at finish
    rw [clearLog,e.located.entry]
    exact first.append (r1.path.append finish)
  · have p0 : At (a := a) l s 622 := h.atSite
    have ok : canRead a.b (a.b.stream+48) 8 :=
      ⟨by decide,g.flagRange.2,.inl g.flagRange.1⟩
    have grant : canWrite a.b (a.b.stream+48) 8 := ⟨by decide,g.flagRange.2,wr⟩
    obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 18) (dst := 5) (by decide +kernel)
      (inst622 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      _ h.stream 48 rfl (a.b.stream+48) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
    rw [value] at r0 p1
    let u := regStep l.actualEntry 622 s 5 flags.toBitVec
    change At (a := a) l u 626 at p1
    have h1 : Active l a u 626 n := h.regNext p1 (by decide)
    have flag : HasWord u 5 flags.toBitVec := word_set (validReg _ (by decide)) _
    obtain ⟨r1,p2⟩ := highMask e p1
    let x := regStep l.actualEntry 626 u 31 (-4096)
    have h2 : Active l a x 628 n := h1.regNext p2 (by decide)
    have hi : HasWord x 31 (-4096) := word_set (validReg _ (by decide)) _
    obtain ⟨r2,p3⟩ := one_addi e p2 (src := 31) (dst := 31) (by decide +kernel)
      (inst628 x (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ hi (-1#12) rfl
    let y := regStep l.actualEntry 628 x 31 (-4097)
    change At (a := a) l y 630 at p3
    have h3 : Active l a y 630 n := h2.regNext p3 (by decide)
    have mask : HasWord y 31 (-4097) := word_set (validReg _ (by decide)) _
    have old : HasWord y 5 flags.toBitVec := by
      have mid : HasWord x 5 flags.toBitVec := flag.regKeep (by decide)
      exact mid.regKeep (by decide)
    obtain ⟨r3,p4⟩ := one_and e p3 (lhs := 5) (rhs := 31) (dst := 5) (by decide +kernel)
      (inst630 y (e.controls _ p3.frame).2.2)
      (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ old mask rfl
    let v := regStep l.actualEntry 630 y 5 (clearValue .credit flags)
    change At (a := a) l v 634 at p4
    have hv : Active l a v 634 n := h3.regNext p4 (by decide)
    have fresh : HasWord v 5 (clearValue .credit flags) := word_set (validReg _ (by decide)) _
    obtain ⟨last,done⟩ := one_store8 e p4 (base := 18) (src := 5) (by decide +kernel)
      (inst634 v (e.controls _ p4.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
      _ _ (a.b.stream+48) hv.stream fresh 48 rfl rfl grant grant.2.1
    let t := storeStep l.actualEntry 634 v (a.physical (a.b.stream+48)) 8 ((clearValue .credit flags).setWidth (8*8))
    change At (a := a) l t 638 at done
    have same : bytes a t = clearFlags a.b .credit flags (bytes a s) :=
      store_bytes e (s := stage l.actualEntry 634 v) (g.writeValid wr) grant (clearValue .credit flags)
    refine ⟨t,?_,hv.storeNext done,bank.cleared g same⟩
    have first := r0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 622,fetchWidth (address l.actualEntry 622) 622,
      [(.read,reg s .x18+48,8)]⟩] s u at first
    have finish := last.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 634,fetchWidth (address l.actualEntry 634) 634,
      [(.write,reg v .x18+48,8)]⟩] v t at finish
    have src : reg s .x18 = a.b.stream := by
      have eq : s.regs.get? .x18 = some a.b.stream := h.stream
      simp [reg,eq]
    have dst : reg v .x18 = a.b.stream := by
      have eq : v.regs.get? .x18 = some a.b.stream := hv.stream
      simp [reg,eq]
    rw [src] at first
    rw [dst] at finish
    rw [clearLog,e.located.entry]
    exact first.append (r1.path.append (r2.path.append (r3.path.append finish)))

end Quic.StreamOut.RISCV64
