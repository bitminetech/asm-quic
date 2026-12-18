import Proofs.QuicRecordSentRISCV64IncSpace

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
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def timeSpaceLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 216, 4, [(.read,p.state + 208,8)]⟩,
   ⟨p.entry + 220, 4, [(.write,p.selected x + 64,8)]⟩]

theorem timeSpace (e : Loaded load a) (c : Control a (placed a.b (original a) a.x.incremented) s)
    (savedFlags : HasWord s 20 (BitVec.ofNat 64 a.x.flags))
    (pc : s.regs.get? .PC = some (address (buffers a).entry 216))
    (ptr : HasWord s 6 (a.b.selected a.x)) :
    ∃ t, Runs a (timeSpaceLog a.b a.x) s t ∧ Control a (placed a.b (original a) a.x.sent) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 224) ∧
      HasWord t 6 (a.b.selected a.x) ∧
      HasWord t 20 (BitVec.ofNat 64 a.x.flags) := by
  have g := e.geometry
  have field : Field a.b (a.b.selected a.x + 64) (a.x.base + 64) :=
    e.input.spaceField g (d := 64) (by decide) (by decide)
  have input := e.input.clockField g
  have read : wordAt (bytes a s) (a.b.state + 208) = BitVec.ofNat 64 a.x.now := by
    rw [input.read g c.view,nowRead e.input.valid]
  have fit : (a.b.state + 208).toNat + 8 ≤ 2^64 := input.fit g
  have p71 := c.atPC e (off := 216) pc
  have align := input.aligned
  have hit := input.hit
  have r71 := one_load8 e p71 (by decide) (src := 9) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c.state 208 rfl (a.b.state + 208) rfl
    ⟨.inr (.inr rfl),align,(.inr (.inl hit))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r71
  rw [mappedWord (a := a) (s := s) fit (show bytes a s = bytes a s from rfl),read] at r71
  let u72 := regStep load.actualEntry 216 s 5 (BitVec.ofNat 64 a.x.now)
  have p72 : At (a := a) load u72 220 := r71.2
  have v72 : HasWord u72 5 (BitVec.ofNat 64 a.x.now) := word_set (validReg _ (by decide)) _
  have wp : HasWord u72 6 (a.b.selected a.x) := (ptr.regKeep (by decide))
  have r72 := one_store8 e p72 (by decide) (base := 6) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (a.b.selected a.x + 64) wp v72 64 rfl
    rfl (fieldWrite e field) field.aligned
  let u73 := storeStep load.actualEntry 220 u72 (a.physical (a.b.selected a.x + 64)) 8
    ((BitVec.ofNat 64 (a.x.now)).setWidth (8*8))
  have p73 : At (a := a) load u73 224 := r72.2
  obtain ⟨frame,mem⟩ := store_at (s := u72) (t := u73) e
    (c.frame.mem p72.frame rfl) p73.frame (fieldWrite e field)
    (off := 220) (w := BitVec.ofNat 64 (a.x.now)) rfl
  obtain ⟨view,spill⟩ := stateWrite (t := u73) e c field (StreamDropRx.readLE_bound _ _ 8) mem
  refine ⟨u73,?_,⟨frame,view,spill,
      (c.sp.regKeep (by decide)).storeKeep,
      (c.state.regKeep (by decide)).storeKeep,
      (c.request.regKeep (by decide)).storeKeep,
      (c.conn.regKeep (by decide)).storeKeep⟩,?_,wp.storeKeep,
      (savedFlags.regKeep (by decide)).storeKeep⟩
  · have run := (r71.1.append r72.1)
    simp only [observe,e.width,reg6 wp,reg9 c.state,List.cons_append,List.nil_append] at run
    unfold timeSpaceLog
    rw [e.located.entry]
    exact run
  · rw [e.entry]; exact p73.pc

end Quic.RecordSent.RISCV64
