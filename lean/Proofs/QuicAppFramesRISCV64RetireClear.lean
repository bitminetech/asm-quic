import Proofs.QuicAppFramesRISCV64StoreNext
import Proofs.QuicAppFramesClear
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesRISCV64GateImage
import Proofs.QuicAppFramesRISCV64RetireClearSites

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


def retireClearLog (b : Buffers) : List Event :=
  [⟨address b.entry 348,fetchWidth (address b.entry 348) 348,[]⟩,
   ⟨address b.entry 350,fetchWidth (address b.entry 350) 350,[(.write,b.connection+224,8)]⟩]

theorem clearRetire (e : Loaded l a) (h : Active l a s 348 n) (pre : Prepared a m s .retire) :
    ∃ t, Path engine .linuxRV a.b (retireClearLog a.b) s t ∧
      Active l a t 354 n ∧ Prepared a (retireClear a.b m) t .retire ∧
      Scoped .linuxRV a.b (retireClearLog a.b) := by
  have g := e.geometry
  have wr := retireWrite .linuxRV a.b
  have hit := g.connectionRead (i := 224) (by decide)
  have ok : canWrite a.b (a.b.connection+224) 8 :=
    ⟨by decide,g.connectionAligned (d := 224) (by decide) (by decide),wr⟩
  have p0 := h.atSite
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst348 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0xffffffffffffffff rfl
  let u := regStep l.actualEntry 348 s 5 0xffffffffffffffff
  change At (a := a) l u 350 at p1
  have h1 : Active l a u 350 n := h.regNext p1 (by decide)
  have val : HasWord u 5 0xffffffffffffffff := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_store8 e p1 (base := 9) (src := 5) (by decide +kernel)
    (inst350 u (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (a.b.connection+224) h1.connection val 224 rfl rfl ok ok.2.1
  let t := storeStep l.actualEntry 350 u (a.physical (a.b.connection+224)) 8
    ((0xffffffffffffffff : Address).setWidth (8*8))
  change At (a := a) l t 354 at p2
  have mem : bytes a t = retireClear a.b (bytes a s) :=
    store_bytes e (s := stage l.actualEntry 350 u) (g.writeValid wr) ok 0xffffffffffffffff
  refine ⟨t,?_,h1.storeNext p2,⟨pre.1.writeState g hit mem,?_⟩,?_⟩
  · have path := r1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 350,fetchWidth (address l.actualEntry 350) 350,
      [(.write,reg u .x9+224,8)]⟩] u t at path
    have eq : u.regs.get? .x9 = some a.b.connection := h1.connection
    rw [show reg u .x9 = a.b.connection by simp [reg,eq]] at path
    rw [retireClearLog,e.located.entry];exact r0.path.append path
  · intro eq;exact ((pre.2 eq).regKeep (by decide)).storeKeep
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 348)
    (by change 348 + _ ≤ 774;have := (fw 348).2;omega) (fw 348).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 350)
    (by change 350 + _ ≤ 774;have := (fw 350).2;omega) (fw 350).1 (singleAccess
      (x := (.write,a.b.connection+224,8)) wr)) .empty

end Quic.AppFrames.RISCV64
