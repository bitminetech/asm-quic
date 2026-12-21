import Proofs.QuicOnAckRISCV64Top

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

def rememberLog (b : Buffers) (v : Address) : List Event :=
  [⟨address b.entry 252,fetchWidth (address b.entry 252) 252,[(.read,v+8,8)]⟩,
   ⟨address b.entry 256,fetchWidth (address b.entry 256) 256,[(.write,cell .linuxRV b 112,8)]⟩]

theorem rememberScope (e : Loaded l a) (data : RowData a.b u v row) : Scoped .linuxRV a.b (rememberLog a.b v) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 252)
    (by change 252 + _ ≤ 752;have := (fw 252).2;omega) (fw 252).1 (singleAccess
      (x := (.read,v+8,8)) (.inl (data.hit g (d := 8) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 256)
    (by change 256 + _ ≤ 752;have := (fw 256).2;omega) (fw 256).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 112,8)) (.inr (g.frameWord (off := 112) (by decide) (by decide))))) ?_
  exact .empty

theorem remember (e : Loaded l a) (h : Covered l a q k m u (z.add 4) v n row s 252)
    (data : RowData a.b u v row) :
    ∃ t, Path engine .linuxRV a.b (rememberLog a.b v) s t ∧
      Covered l a q k m u (z.remember row.time) v n row t 258 := by
  have g := e.geometry
  have act := h.walk.sweep.active
  have hit := data.hit g (d := 8) (by decide)
  have fit := subvalid g.state hit
  let u0 := s
  have p0 := act.atSite
  have src0 : HasWord u0 5 (v) := h.walk.ptr
  have base0 : reg u0 .x5 = v := by
    change u0.regs.get? .x5 = some (v) at src0
    simp [reg,src0]
  have rd0 : canRead a.b (v+8) 8 := ⟨by decide,data.align g (d := 8) (by decide) (by decide),.inl hit⟩
  have val0 : mappedBytes (mapping a u0) (v+8) 8 = row.time :=
    (mappedWord fit rfl).trans ((h.walk.sweep.bank.stateWord g hit).trans data.time)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 5) (dst := 29) (by decide +kernel)
    (inst252 u0 (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src0 8 rfl (v+8) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 252 u0 29 (row.time)
  change At (a := a) l u1 256 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 252,
    fetchWidth (address l.actualEntry 252) 252,[(.read,reg u0 .x5+8,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,base0] at r0
  have h1 : HasWord u1 29 (row.time) := word_set (validReg _ (by decide)) _
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := act.sp.regKeep (by decide)
  have ok1 := wordSlot (a := a) g (d := 112) (by decide) (by decide)
  let u2 := storeStep l.actualEntry 256 u1 (a.physical (cell .linuxRV a.b 112)) 8
    ((row.time).setWidth (8*8))
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 29) (by decide +kernel)
    (inst256 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (row.time) (cell .linuxRV a.b 112) sp1 h1 112 rfl rfl ok1.1 ok1.1.2.1
  change At (a := a) l u2 258 at p2
  have sp2 : HasWord u2 2 (a.b.fp .linuxRV) := sp1.storeKeep
  have m1 := slot_store (off := 256) (w := row.time) (s := u1) e ok1
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 256,
    fetchWidth (address l.actualEntry 256) 256,[(.write,reg u1 .x2 + 112,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp1] at r1
  have bank : Installed .linuxRV a.b u (bytes a u2) (localSlots a q k m (z.remember row.time)) := by
    rw [m1]
    exact saveTime (z := z) g h.walk.sweep.bank _
  refine ⟨u2,r0.append r1,⟨⟨⟨p2,?_,?_,?_,?_,?_,?_,?_⟩,bank,?_,?_⟩,?_,?_⟩,?_,?_⟩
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
  · exact h.number
  · exact h.info


end Quic.OnAck.RISCV64
