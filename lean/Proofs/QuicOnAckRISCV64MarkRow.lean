import Proofs.QuicOnAckRISCV64Remember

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

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

def markLog (b : Buffers) (v : Address) : List Event :=
  [⟨address b.entry 258,fetchWidth (address b.entry 258) 258,[]⟩,
   ⟨address b.entry 262,fetchWidth (address b.entry 262) 262,[(.write,v+16,8)]⟩]

theorem markScope (e : Loaded l a) (data : RowData a.b u v row) : Scoped .linuxRV a.b (markLog a.b v) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 258)
    (by change 258 + _ ≤ 752;have := (fw 258).2;omega) (fw 258).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 262)
    (by change 262 + _ ≤ 752;have := (fw 262).2;omega) (fw 262).1 (singleAccess
      (x := (.write,v+16,8)) (.inl (data.hit g (d := 16) (by decide))))) ?_
  exact .empty

theorem mark (e : Loaded l a) (h : Covered l a q k m u z v n row s 258)
    (data : RowData a.b u v row) :
    ∃ t, Path engine .linuxRV a.b (markLog a.b v) s t ∧
      Walking l a q k m (markRow u v row) z v n t 266 := by
  have g := e.geometry
  have act := h.walk.sweep.active
  have hit := data.hit g (d := 16) (by decide)
  let u0 := s
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_ori e (off := 258) p0 (src := 7) (dst := 7) (by decide +kernel)
    (inst258 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.info 4 rfl
  let u1 := regStep l.actualEntry 258 u0 7 (row.info ||| 4)
  change At (a := a) l u1 262 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 258,
    fetchWidth (address l.actualEntry 258) 258,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 7 (row.info ||| 4) := word_set (validReg _ (by decide)) _
  have ok : canWrite a.b (v+16) 8 ∧ (v+16).toNat+8 ≤ 2^64 :=
    ⟨⟨by decide,data.align g (d := 16) (by decide) (by decide),.inl hit⟩,subvalid g.state hit⟩
  let t := storeStep l.actualEntry 262 u1 (a.physical (v+16)) 8 ((row.info ||| 4).setWidth (8*8))
  have src : HasWord u1 5 v := h.walk.ptr.regKeep (by decide)
  obtain ⟨mv,pc⟩ := one_store8 e p1 (base := 5) (src := 7) (by decide +kernel)
    (inst262 u1 (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (row.info ||| 4) (v+16) src h1 16 rfl rfl ok.1 ok.1.2.1
  have ptr : reg u1 .x5 = v := by
    change u1.regs.get? .x5 = some v at src
    simp [reg,src]
  have r1 := mv.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 262,
    fetchWidth (address l.actualEntry 262) 262,[(.write,reg u1 .x5+16,8)]⟩] u1 t at r1
  rw [← e.located.entry,ptr] at r1
  have mem := slot_store (off := 262) (w := row.info ||| 4) (s := u1) e ok
  refine ⟨t,r0.append r1,⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.walk.sweep.bank.update g hit mem,?_,?_⟩,?_,?_⟩
  all_goals apply HasWord.storeKeep
  all_goals iterate 1 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection
  · exact h.walk.sweep.batch
  · exact h.walk.sweep.selected
  · exact h.walk.ptr
  · exact h.walk.left

end Quic.OnAck.RISCV64
