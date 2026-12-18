import Proofs.QuicRecordSentRISCV64NumberSlot

noncomputable section
namespace Quic.RecordSent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 25000
set_option maxHeartbeats 320000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def stampSlotLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 88, 4, [(.read,p.state + 208,8)]⟩,
   ⟨p.entry + 92, 4, [(.write,p.slot x + 8,8)]⟩]

theorem stampSlot (e : Loaded load a) (c : Control a (placed a.b (original a) a.x.numbered) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 88))
    (ptr : HasWord s 6 (a.b.slot a.x)) :
    ∃ t, Runs a (stampSlotLog a.b a.x) s t ∧ Control a (placed a.b (original a) a.x.stamped) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 96) ∧
      HasWord t 6 (a.b.slot a.x) := by
  have g := e.geometry
  have field := e.input.slotField g (d := 8) (by decide) (by decide)
  have input := e.input.clockField g
  have read : wordAt (bytes a s) (a.b.state + 208) = BitVec.ofNat 64 a.x.now := by
    rw [input.read g c.view, clockNumbered e.input.valid]
  have fit : (a.b.state + 208).toNat + 8 ≤ 2^64 := input.fit g
  have p33 := c.atPC e (off := 88) pc
  have align := input.aligned
  have hit := input.hit
  have r33 := one_load8 e p33 (by decide) (src := 9) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c.state 208 rfl (a.b.state + 208) rfl
    ⟨.inr (.inr rfl),align,(.inr (.inl hit))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r33
  rw [mappedWord (a := a) (s := s) fit (show bytes a s = bytes a s from rfl),read] at r33
  let u34 := regStep load.actualEntry 88 s 5 (BitVec.ofNat 64 a.x.now)
  have p34 : At (a := a) load u34 92 := r33.2
  have v34 : HasWord u34 5 (BitVec.ofNat 64 a.x.now) := word_set (validReg _ (by decide)) _
  have r34 := one_store8 e p34 (by decide) (base := 6) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (a.b.slot a.x + 8) (ptr.regKeep (by decide)) v34 8 rfl
    rfl (fieldWrite e field) field.aligned
  let u35 := storeStep load.actualEntry 92 u34 (a.physical (a.b.slot a.x + 8)) 8
    ((BitVec.ofNat 64 (a.x.now)).setWidth (8*8))
  have p35 : At (a := a) load u35 96 := r34.2
  obtain ⟨frame,mem⟩ := store_at (s := u34) (t := u35) e
    (c.frame.mem p34.frame rfl) p35.frame (fieldWrite e field)
    (off := 92) (w := BitVec.ofNat 64 (a.x.now)) rfl
  obtain ⟨view,spill⟩ := stateWrite (t := u35) e c field (StreamDropRx.readLE_bound _ _ 8) mem
  have wp : HasWord u34 6 (a.b.slot a.x) := ptr.regKeep (by decide)
  refine ⟨u35,?_,⟨frame,view,spill,
      (c.sp.regKeep (by decide)).storeKeep,
      (c.state.regKeep (by decide)).storeKeep,
      (c.request.regKeep (by decide)).storeKeep,
      (c.conn.regKeep (by decide)).storeKeep⟩,?_,(ptr.regKeep (by decide)).storeKeep⟩
  · have run := (r33.1.append r34.1)
    simp only [observe,e.width,reg9 c.state,reg6 wp,List.cons_append,List.nil_append] at run
    unfold stampSlotLog
    rw [e.located.entry]
    exact run
  · rw [e.entry]; exact p35.pc

end Quic.RecordSent.RISCV64
