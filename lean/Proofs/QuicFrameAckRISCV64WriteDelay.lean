import Proofs.QuicFrameAckRISCV64ReadDelay
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckRISCV64DelaySites
import Proofs.QuicFrameAckRISCV64Prologue

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

def writeDelayLog (b : Buffers) : List Event :=
  [⟨address b.entry 150,fetchWidth (address b.entry 150) 150,[(.write,workAt b 88,8)]⟩]

theorem writeDelayScope (e : Loaded l a) : Scoped .linuxRV a.b (writeDelayLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 150)
    (by change 150 + _ ≤ 536;have := (fw 150).2;omega) (fw 150).1 (singleAccess
      (x := (.write,workAt a.b 88,8)) (.inr (.inl (g.workHit (d := 88) (by decide) (by decide)))))) ?_
  exact .empty

theorem writeDelay (e : Loaded l a) {u0 : RAMMachine} {m : Bytes} {q : Input}
    {cursor stop count value largest : Address}
    (act : Active l a q u0 150)
    (bank : Working .linuxRV a.b m (bytes a u0) (held a)
      [(64,largest),(104,0),(96,q.kind)])
    (cur : HasWord u0 18 cursor)
    (last : HasWord u0 19 stop)
    (num : HasWord u0 22 count)
    (scaledValue : HasWord u0 7 value) :
    ∃ t, Path engine .linuxRV a.b (writeDelayLog a.b) u0 t ∧
      Active l a q t 154 ∧
      Working .linuxRV a.b m (bytes a t) (held a)
        [(88,value),(64,largest),(104,0),(96,q.kind)] ∧
      HasWord t 18 cursor ∧ HasWord t 19 stop ∧ HasWord t 22 count := by
  have g := e.geometry
  have ok : writes .linuxRV a.b (workAt a.b 88) 8 := (.inr (.inl (g.workHit (d := 88) (by decide) (by decide))))
  have permit : canWrite a.b (workAt a.b 88) 8 ∧ (workAt a.b 88).toNat+8 ≤ 2^64 :=
    ⟨⟨by decide,g.workAligned (d := 88) (by decide) (by decide),ok⟩,g.workFit (d := 88) (by decide)⟩
  let t := storeStep l.actualEntry 150 u0 (a.physical (workAt a.b 88)) 8
    (value.setWidth (8*8))
  have p0 := act.atSite
  obtain ⟨mv,p1⟩ := one_store8 e p0 (base := 26) (src := 7) (by decide +kernel)
    (inst150 u0 (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ value (workAt a.b 88) act.work scaledValue 88 rfl rfl permit.1 permit.1.2.1
  have mem := slot_store (off := 150) (w := value) (s := u0) e permit
  have result := bank.workWrite g (i := 88) (by decide) (by simp) mem
  have path := mv.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 150,
    fetchWidth (address l.actualEntry 150) 150,[(.write,reg u0 .x26+88,8)]⟩] u0 t at path
  have loc : reg u0 .x26 = a.b.work := by
    have h : u0.regs.get? .x26 = some a.b.work := act.work
    simp [reg,h]
  rw [← e.located.entry,loc] at path
  exact ⟨t,path,⟨p1,act.sp.storeKeep,act.arena.storeKeep,act.work.storeKeep,
    act.space.storeKeep,act.connection.storeKeep,act.ranges.storeKeep⟩,result,
    cur.storeKeep,last.storeKeep,num.storeKeep⟩

end Quic.FrameAck.RISCV64
