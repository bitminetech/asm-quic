import Proofs.QuicOnAckRISCV64RecordTop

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

def saveSendLog (b : Buffers) (v : Address) : List Event :=
  [⟨address b.entry 400,fetchWidth (address b.entry 400) 400,[(.read,v+8,8)]⟩,
   ⟨address b.entry 404,fetchWidth (address b.entry 404) 404,[(.write,cell .linuxRV b 112,8)]⟩]

theorem saveSendScope (e : Loaded l a) (data : RowData a.b u v row) : Scoped .linuxRV a.b (saveSendLog a.b v) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 400)
    (by change 400 + _ ≤ 752;have := (fw 400).2;omega) (fw 400).1 (singleAccess
      (x := (.read,v+8,8)) (.inl (data.hit g (d := 8) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 404)
    (by change 404 + _ ≤ 752;have := (fw 404).2;omega) (fw 404).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 112,8)) (.inr (g.frameWord (off := 112) (by decide) (by decide))))) ?_
  exact .empty

theorem saveSend (e : Loaded l a) (h : Pending l a q k m u (z.add 4) v n row s 400)
    (data : RowData a.b u v row) :
    ∃ t, Path engine .linuxRV a.b (saveSendLog a.b v) s t ∧
      Pending l a q k m u (z.remember row.time) v n row t 406 := by
  have g := e.geometry
  have act := h.1.cursor.sweep.active
  have hit := data.hit g (d := 8) (by decide)
  have fit := subvalid g.state hit
  let u0 := s
  have p0 := act.atSite
  have src0 : HasWord u0 10 (v) := h.1.ptr
  have base0 : reg u0 .x10 = v := by
    change u0.regs.get? .x10 = some (v) at src0
    simp [reg,src0]
  have rd0 : canRead a.b (v+8) 8 := ⟨by decide,data.align g (d := 8) (by decide) (by decide),.inl hit⟩
  have val0 : mappedBytes (mapping a u0) (v+8) 8 = row.time :=
    (mappedWord fit rfl).trans ((h.1.cursor.sweep.bank.stateWord g hit).trans data.time)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 10) (dst := 29) (by decide +kernel)
    (inst400 u0 (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src0 8 rfl (v+8) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 400 u0 29 (row.time)
  change At (a := a) l u1 404 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 400,
    fetchWidth (address l.actualEntry 400) 400,[(.read,reg u0 .x10+8,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,base0] at r0
  have h1 : HasWord u1 29 (row.time) := word_set (validReg _ (by decide)) _
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := act.sp.regKeep (by decide)
  have ok1 := wordSlot (a := a) g (d := 112) (by decide) (by decide)
  let u2 := storeStep l.actualEntry 404 u1 (a.physical (cell .linuxRV a.b 112)) 8
    ((row.time).setWidth (8*8))
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 29) (by decide +kernel)
    (inst404 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (row.time) (cell .linuxRV a.b 112) sp1 h1 112 rfl rfl ok1.1 ok1.1.2.1
  change At (a := a) l u2 406 at p2
  have sp2 : HasWord u2 2 (a.b.fp .linuxRV) := sp1.storeKeep
  have m1 := slot_store (off := 404) (w := row.time) (s := u1) e ok1
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 404,
    fetchWidth (address l.actualEntry 404) 404,[(.write,reg u1 .x2 + 112,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp1] at r1
  have bank : Installed .linuxRV a.b u (bytes a u2) (localSlots a q k m (z.remember row.time)) := by
    rw [m1]
    exact saveTime (z := z) g h.1.cursor.sweep.bank _
  refine ⟨u2,r0.append r1,⟨⟨⟨⟨p2,?_,?_,?_,?_,?_,?_,?_⟩,bank,?_,?_⟩,?_⟩,?_,?_⟩,?_⟩
  all_goals apply HasWord.storeKeep
  all_goals iterate 1 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection
  · exact h.1.cursor.sweep.batch
  · exact h.1.cursor.sweep.selected
  · exact h.1.cursor.index
  · exact h.1.ptr
  · exact h.1.info
  · exact h.2

end Quic.OnAck.RISCV64
