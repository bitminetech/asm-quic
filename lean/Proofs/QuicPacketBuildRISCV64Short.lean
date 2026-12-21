import Proofs.QuicPacketBuildLeading
import Proofs.QuicPacketBuildRISCV64ShortSetup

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

def shortBackLog (b : Buffers) : List Event :=
  [⟨address b.entry 390,fetchWidth (address b.entry 390) 390,[]⟩]

theorem shortBackScope (e : Loaded l a) : Scoped .linuxRV a.b (shortBackLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 390)
    (by change 390 + _ ≤ 520;have := (fw 390).2;omega) (fw 390).1 noAccess) ?_
  exact .empty

structure NumberReady (l : Load .linuxRV) (a : Invocation) (t : RAMMachine)
    (xs : List UInt8) (gap : Nat) : Prop where
  active : Active l a t 392 a.b.cursor
  sprec : HasWord t 24 a.b.sprec
  bytesSet : Leading .linuxRV a.b (bytes a a.initial) (bytes a t)
    (kept a) xs gap
  dst : HasWord t 22 (a.b.atByte (xs.length+gap))

def shortLog (b : Buffers) :=
  shortSetupLog b ++ copyLog .short b (destMove b 1) ++ shortBackLog b

theorem shortScope (e : Loaded l a) : Scoped .linuxRV a.b (shortLog a.b) :=
  ((shortSetupScope e).append (copyScope (j := .short) e (e.geometry.destRoom (n := 1) (by decide)))).append
    (shortBackScope e)

theorem shortCost {b : Buffers} (g : Geometry .linuxRV b) : (shortLog b).length ≤ 152 := by
  rw [shortLog,List.length_append,List.length_append]
  have h := copyCost .short b (destMove b 1)
  change _ ≤ 7*b.destinationSize+1 at h
  have : (shortSetupLog b).length = 7 := rfl
  have : (shortBackLog b).length = 1 := rfl
  have := g.cid
  omega

theorem shortPath (e : Loaded l a) (c : HeaderStart a l s 348) :
    ∃ t, Path engine .linuxRV a.b (shortLog a.b) s t ∧
      NumberReady l a t (shortBytes a.b (bytes a a.initial)) 0 := by
  have g := e.geometry
  obtain ⟨u,setup,ready⟩ := shortSetup e c
  obtain ⟨v,copy,h,sprec,put,dst⟩ := copyRun e ready (g.destRoom (by decide)) rfl
  let xs := shortBytes a.b (bytes a a.initial)
  let dest := a.b.atByte (xs.length+0)
  have loc : HasWord v 10 dest := by
    rw [shortEnd a.b (bytes a a.initial)] at dst
    exact dst
  have p := h.atSite
  obtain ⟨r,p1⟩ := one_add e p (lhs := 0) (rhs := 10) (dst := 22) (by decide +kernel)
    (inst390 v (e.controls _ p.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl loc rfl
  rw [show (0 : Address)+dest = dest by simp] at r p1
  let t := regStep l.actualEntry 390 v 22 dest
  have run : Path engine .linuxRV a.b (shortBackLog a.b) v t := by
    rw [shortBackLog,e.located.entry]
    exact r.path
  refine ⟨t,(setup.append copy).append run,h.regNext p1 (by decide),sprec.regKeep (by decide),
    ?_,word_set (validReg _ (by decide)) _⟩
  unfold t
  rw [moveMem]
  exact put.short g

end Quic.PacketBuild.RISCV64
