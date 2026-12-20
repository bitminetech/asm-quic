import Proofs.QuicStreamOutUpdate
import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64ChargeSites

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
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

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


open Quic.HeapFree.RISCV64 (Condition)
variable {tag : Address} {ans : StreamFrame.Result}

def publishFinLog (b : Buffers) : List Event :=
    [⟨address b.entry 986,fetchWidth (address b.entry 986) 986,[(.read,b.stream+48,8)]⟩,
     ⟨address b.entry 990,fetchWidth (address b.entry 990) 990,[]⟩,
     ⟨address b.entry 994,fetchWidth (address b.entry 994) 994,[(.write,b.stream+48,8)]⟩]

theorem publishFinScope (e : Loaded l a) : Scoped .linuxRV a.b (publishFinLog a.b) := by
  have g := e.geometry
  have rd : reads .linuxRV a.b (a.b.stream+48) 8 := .inl g.flagRange.1
  have wr := flagWrite .linuxRV a.b
  have fw (d : Nat) : 0 < fetchWidth (address a.b.entry d) d ∧ fetchWidth (address a.b.entry d) d ≤ 4 := by
    unfold fetchWidth;split <;> decide
  have bound (v : Nat) (hv : v ≤ 1000) : v + fetchWidth (address a.b.entry v) v ≤ (a.b.code .linuxRV).size := by
    change _ ≤ 1040
    have := (fw v).2
    omega
  refine Scoped.cons (g.observed (d := 986) (bound _ (by decide)) (fw _).1
    (singleAccess (x := (.read,a.b.stream+48,8)) rd)) ?_
  refine Scoped.cons (g.observed (d := 990) (bound _ (by decide)) (fw _).1
    noAccess) ?_
  refine Scoped.cons (g.observed (d := 994) (bound _ (by decide)) (fw _).1
    (singleAccess (x := (.write,a.b.stream+48,8)) wr)) ?_
  exact .empty

theorem publishFin (e : Loaded l a) (src : DataAt l a s 986 q) :
    ∃ t, Path engine .linuxRV a.b (publishFinLog a.b) s t ∧
      DataAt l a t 998 (markFin q) := by
  have g := e.geometry
  have value := src.flags e
  unfold guardWord at value
  have wr := flagWrite .linuxRV a.b
  obtain ⟨h,m,bank,data⟩ := src
  have p0 : At (a := a) l s 986 := h.atSite
  have ok : canRead a.b (a.b.stream+48) 8 :=
    ⟨by decide,g.flagRange.2,.inl g.flagRange.1⟩
  have grant : canWrite a.b (a.b.stream+48) 8 := ⟨by decide,g.flagRange.2,wr⟩
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 18) (dst := 5) (by decide +kernel)
    (inst986 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h.stream 48 rfl (a.b.stream+48) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [value] at r0 p1
  let u := regStep l.actualEntry 986 s 5 q.flags.toBitVec
  change At (a := a) l u 990 at p1
  have h1 : Active l a u 990 q.wire.length := h.regNext p1 (by decide)
  have flag : HasWord u 5 q.flags.toBitVec := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_ori e p1 (src := 5) (dst := 5) (by decide +kernel)
    (inst990 u (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ flag 32 rfl
  let v := regStep l.actualEntry 990 u 5 ((markFin q).flags.toBitVec)
  change At (a := a) l v 994 at p2
  have hv : Active l a v 994 q.wire.length := h1.regNext p2 (by decide)
  have fresh : HasWord v 5 ((markFin q).flags.toBitVec) := word_set (validReg _ (by decide)) _
  obtain ⟨last,done⟩ := one_store8 e p2 (base := 18) (src := 5) (by decide +kernel)
    (inst994 v (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (a.b.stream+48) hv.stream fresh 48 rfl rfl grant grant.2.1
  let t := storeStep l.actualEntry 994 v (a.physical (a.b.stream+48)) 8 (((markFin q).flags.toBitVec).setWidth (8*8))
  change At (a := a) l t 998 at done
  have same : bytes a t = flagStore a.b (markFin q).flags (bytes a s) :=
    store_bytes e (s := stage l.actualEntry 994 v) (g.writeValid wr) grant ((markFin q).flags.toBitVec)
  refine ⟨t,?_,hv.storeNext done,flagStore a.b (markFin q).flags m,
    bank.writeState g g.flagRange.1 same,data.setFlags g (markFin q).flags⟩
  have first := r0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 986,fetchWidth (address l.actualEntry 986) 986,
    [(.read,reg s .x18+48,8)]⟩] s u at first
  have finish := last.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 994,fetchWidth (address l.actualEntry 994) 994,
    [(.write,reg v .x18+48,8)]⟩] v t at finish
  have fromStream : reg s .x18 = a.b.stream := by
    have eq : s.regs.get? .x18 = some a.b.stream := h.stream
    simp [reg,eq]
  have dst : reg v .x18 = a.b.stream := by
    have eq : v.regs.get? .x18 = some a.b.stream := hv.stream
    simp [reg,eq]
  rw [fromStream] at first
  rw [dst] at finish
  rw [publishFinLog,e.located.entry]
  exact first.append (r1.path.append finish)

end Quic.StreamOut.RISCV64
