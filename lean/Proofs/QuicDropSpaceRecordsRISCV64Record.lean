import Proofs.QuicDropSpaceRecordsRISCV64Config
import Proofs.QuicDropSpaceRecordsRISCV64SpaceArgs

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress)
open Quic.Put24.Contract (Load)
open Registered (Public Input Loan Buffers Loaded Valid Mirrors Fits)
set_option maxRecDepth 50000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}

open Registered (w wn offset conn position)
variable {d : Bytes} {i : Nat}

def KeptByLeaf (r : Register) :=
  ¬ changed r ∨ r ∈ [.x2,.x9,.x18,.x19,.x25]

theorem Current.transfer (f : Current g d m) (eq : t.mem = m.mem)
    (keep : ∀ r, KeptByLeaf r → t.regs.get? r = m.regs.get? r) : Current g d t := by
  have read : g.read t = g.read m := by unfold Guest.read;rw [eq]
  refine ⟨⟨⟨fun r hr => (keep _ (.inl hr)).trans (f.regs _ hr),?_,?_⟩,
    (keep _ (.inr (by decide))).trans f.sp,?_⟩,?_⟩
  · unfold MemoryFrame;rw [eq];exact f.ram
  · intro i hi;rw [eq];exact f.retains i hi
  · intro i hi
    refine Eq.trans (wordSame ?_) (f.kept i hi)
    intro j hj
    rw [read]
  · rw [read];exact f.state

theorem Config.returned (f : Config g d m) (h : Grants g) {val : Address}
    (mem : t.mem = (patchWord m (savePhys g 15) val).mem)
    (keep : ∀ r, KeptByLeaf r → t.regs.get? r = m.regs.get? r) :
    Config g d t ∧ g.word t (slot g 120) = val := by
  have cur := f.write h (i := 15) (by decide) (by decide) val
  have next : Current g d t := cur.transfer mem (by intro r hr;unfold store;rw [wordRegs];exact keep r hr)
  refine ⟨⟨next,(keep _ (.inr (by decide))).trans f.base,
    (keep _ (.inr (by decide))).trans f.space,(keep _ (.inr (by decide))).trans f.statePtr⟩,?_⟩
  refine Eq.trans (wordSame ?_) (storeAt (m := m) h (i := 15) (by decide) val)
  intro j hj
  unfold Guest.read store
  rw [mem]

open Quic.RecordAt.RISCV64 (inputWords referenceWord call15)

theorem RecordArgs.returned (f : RecordArgs g i d m) (h : Platform g) :
    ∃ t, Chain g m (recordTrace g.key) t ∧ Loop g i d t ∧ At g t 66 ∧
      g.word t (slot g 120) = w (position g.a.r i) := by
  let c := f.context h
  have entry : c.p.pc = g.base-672 := rfl
  have link : c.p.target = spot g 66 := rfl
  have words : inputWords ⟨c,c.p.entry⟩ = Registered.args g.a.r i := by
    unfold inputWords
    dsimp only
    rw [← c.ringBase,← c.capacity,← c.head,← c.index];rfl
  obtain ⟨_,valid,value⟩ := h.valid.lookup f.inside
  rw [← words] at valid value
  have path := Chain.record (g := g) c entry link valid (Quic.RecordAt.RISCV64.execution c) (recordPath h.toGrants c entry)
  have obs : Quic.RecordAt.RISCV64.events ⟨c,c.p.entry⟩ = recordTrace g.key := by
    obtain ⟨pcs,data⟩ := Quic.RecordAt.RISCV64.observations c
    unfold Quic.RecordAt.RISCV64.events
    dsimp only
    rw [pcs,data];rfl
  rw [obs] at path
  let t := call15 c.p
  obtain ⟨_,ip,regs⟩ := Quic.RecordAt.RISCV64.callGuarantee c
  have keep (r : Register) (hr : KeptByLeaf r) : t.regs.get? r = m.regs.get? r := by
    refine regs r ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals intro eq;subst r;rcases hr with no|inside
    all_goals first | exact no (by decide) | revert inside;decide
  have val : referenceWord c = w (position g.a.r i) := value
  have mem := Quic.RecordAt.RISCV64.exactEffect c
  rw [val] at mem
  obtain ⟨next,result⟩ := f.toConfig.returned h.toGrants (t := t) (val := w (position g.a.r i)) mem keep
  exact ⟨t,path,⟨next,(keep _ (.inr (by decide))).trans f.idx⟩,ip,result⟩


end Quic.DropSpaceRecords.RISCV64
