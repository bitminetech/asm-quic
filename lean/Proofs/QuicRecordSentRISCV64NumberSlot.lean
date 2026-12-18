import Proofs.QuicRecordSentRISCV64ReserveSlot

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

def numberSlotLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 80, 4, [(.read,p.request + 8,8)]⟩,
   ⟨p.entry + 84, 4, [(.write,p.slot x,8)]⟩]

theorem numberSlot (e : Loaded load a) (c : Control a (placed a.b (original a) a.x.reserve) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 80))
    (ptr : HasWord s 6 (a.b.slot a.x)) :
    ∃ t, Runs a (numberSlotLog a.b a.x) s t ∧ Control a (placed a.b (original a) a.x.numbered) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 88) ∧
      HasWord t 6 (a.b.slot a.x) := by
  have g := e.geometry
  have field : Field a.b (a.b.slot a.x) a.x.record :=
    e.input.firstField g
  have input := g.requestWord (d := 8) (by decide) (by decide)
  have read : wordAt (bytes a s) (a.b.request + 8) = BitVec.ofNat 64 a.x.pn :=
    e.input.requestRead g c.view (d := 8) (by decide) (by decide)
  have fit : (a.b.request + 8).toNat + 8 ≤ 2^64 := subvalid g.event input.hit
  have p31 := c.atPC e (off := 80) pc
  have align := input.aligned
  have hit := input.hit
  have r31 := one_load8 e p31 (by decide) (src := 18) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c.request 8 rfl (a.b.request + 8) rfl
    ⟨.inr (.inr rfl),align,(.inl hit)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r31
  rw [mappedWord (a := a) (s := s) fit (show bytes a s = bytes a s from rfl),read] at r31
  let u32 := regStep load.actualEntry 80 s 5 (BitVec.ofNat 64 a.x.pn)
  have p32 : At (a := a) load u32 84 := r31.2
  have v32 : HasWord u32 5 (BitVec.ofNat 64 a.x.pn) := word_set (validReg _ (by decide)) _
  have r32 := one_store8 e p32 (by decide) (base := 6) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (a.b.slot a.x) (ptr.regKeep (by decide)) v32 0 rfl
    (by change a.b.slot a.x + 0 = _; exact BitVec.add_zero _) (fieldWrite e field) field.aligned
  let u33 := storeStep load.actualEntry 84 u32 (a.physical (a.b.slot a.x)) 8
    ((BitVec.ofNat 64 (a.x.pn)).setWidth (8*8))
  have p33 : At (a := a) load u33 88 := r32.2
  obtain ⟨frame,mem⟩ := store_at (s := u32) (t := u33) e
    (c.frame.mem p32.frame rfl) p33.frame (fieldWrite e field)
    (off := 84) (w := BitVec.ofNat 64 (a.x.pn)) rfl
  obtain ⟨view,spill⟩ := stateWrite (t := u33) e c field (Nat.lt_trans e.input.valid.packet (by decide)) mem
  have wp : HasWord u32 6 (a.b.slot a.x) := ptr.regKeep (by decide)
  refine ⟨u33,?_,⟨frame,view,spill,
      (c.sp.regKeep (by decide)).storeKeep,
      (c.state.regKeep (by decide)).storeKeep,
      (c.request.regKeep (by decide)).storeKeep,
      (c.conn.regKeep (by decide)).storeKeep⟩,?_,(ptr.regKeep (by decide)).storeKeep⟩
  · have run := (r31.1.append r32.1)
    simp only [observe,e.width,reg18 c.request,reg6 wp,List.cons_append,List.nil_append] at run
    unfold numberSlotLog
    rw [e.located.entry]
    exact run
  · rw [e.entry]; exact p33.pc

end Quic.RecordSent.RISCV64
