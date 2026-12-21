import Proofs.QuicOnAckRISCV64Staged

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

def advanceLog (b : Buffers) (k : SpaceID) : List Event :=
  [⟨address b.entry 136,fetchWidth (address b.entry 136) 136,[(.write,k.ptr b+16,8)]⟩]

theorem advanceScope (e : Loaded l a) (k : SpaceID) : Scoped .linuxRV a.b (advanceLog a.b k) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 136)
    (by change 136 + _ ≤ 752;have := (fw 136).2;omega) (fw 136).1 (singleAccess
      (x := (.write,k.ptr a.b+16,8)) (.inl (g.priorHit k)))) ?_
  exact .empty

theorem advance (e : Loaded l a) {f : Address}
    (h : Staged l a q k m m f s 136) :
    ∃ t, Path engine .linuxRV a.b (advanceLog a.b k) s t ∧
      Staged l a q k m (saveLargest a.b m k) f t 140 := by
  have g := e.geometry
  have act := h.active
  have hit := g.priorHit k
  have ok : canWrite a.b (k.ptr a.b+16) 8 ∧ (k.ptr a.b+16).toNat+8 ≤ 2^64 :=
    ⟨⟨by decide,g.priorAligned k,.inl hit⟩,subvalid g.state hit⟩
  let t := storeStep l.actualEntry 136 s (a.physical (k.ptr a.b+16)) 8 ((largest a.b m).setWidth (8*8))
  obtain ⟨mv,pc⟩ := one_store8 e act.atSite (base := 24) (src := 5) (by decide +kernel)
    (inst136 s (e.controls _ act.atSite.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (largest a.b m) (k.ptr a.b+16) h.ptr h.high 16 rfl rfl ok.1 ok.1.2.1
  have ptr : reg s .x24 = k.ptr a.b := by
    have src := h.ptr
    change s.regs.get? .x24 = some (k.ptr a.b) at src
    simp [reg,src]
  have r0 := mv.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 136,
    fetchWidth (address l.actualEntry 136) 136,[(.write,reg s .x24+16,8)]⟩] s t at r0
  rw [← e.located.entry,ptr] at r0
  have mem := slot_store (off := 136) (w := largest a.b m) (s := s) e ok
  exact ⟨t,r0,⟨pc,act.sp.storeKeep,act.arena.storeKeep,act.ranges.storeKeep,act.space.storeKeep,
    act.count.storeKeep,act.delay.storeKeep,act.connection.storeKeep⟩,
    h.bank.update g hit mem,h.batch.storeKeep,h.ptr.storeKeep,h.high.storeKeep⟩

end Quic.OnAck.RISCV64
