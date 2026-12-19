import Expected.QuicDiscardSpaceRISCV64RecordEnv
import Proofs.QuicDiscardSpaceRISCV64RecordResume
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



variable {d : Children l}

open Quic.DropSpaceRecords.RISCV64 (Guest Frame Platform model Grants)
open Quic.Vget (relativeAddress)

theorem RecordsStart.grants (h : RecordsStart a s) (e : Loaded l a) (z : RecordEnv a d)
    (live : repeated a = false) : Grants (recordGuest a d s) := by
  let g := recordGuest a d s
  let p := buffers a
  have fixed : CallFrame a s := h.fixed
  have lift {m} (f : Frame g m) := child_frame e fixed f
  obtain ⟨status,_,st,mp,_⟩ := e.translation s fixed
  have statusEq : g.status = status := by
    change (s.regs.get? .mstatus).getD _ = _
    rw [st];rfl
  have ra : s.regs.get? .x1 = some g.resume :=
    Eq.trans (show s.regs.get? .x1 = some (linkPC p .records) from h.link)
      (congrArg some (continuation_eq (bound_calls e d) .records).symm)
  refine ⟨record_valid e.geometry d a.input live (fun _ => True),h.placed e z.text,?_,
    h.input e,h.entryPC e d,ra,h.stackPtr d,h.state,h.request,h.original,
    fun i _ => record_even z i,?_,z.codeAligned,z.away,guest_aligned e d s,
    fun v _ w _ => child_unique e (writable_scope e w),
    fun v w => e.writeLinear _ _ (guest_writer e w),?_,?_,h.saveEntry e z,
    (fixed.1 .misa (by unfold volatileReg;decide)).symm.trans z.misa,
    (fixed.1 .senvcfg (by unfold volatileReg;decide)).symm.trans z.supervisor,
    (fixed.1 .menvcfg (by unfold volatileReg;decide)).symm.trans z.machine,
    (e.live s fixed).1,st.trans (congrArg some statusEq.symm),?_,?_,
    fun m f => (e.live m (lift f)).2.1,fun m f => (e.live m (lift f)).2.2,
    fun m f => z.platform.instruction m (lift f),fun m f => z.platform.read m (lift f),
    fun m f => z.platform.word m (lift f)⟩
  · dsimp only [recordGuest,recordInput,recordBuffers]
    have node := h.node e
    unfold req arena bytes at node
    exact node
  · change Sail.BitVec.access (continuation (d.load .records)) 0 = 0#1
    rw [continuation_eq (bound_calls e d)]
    unfold linkPC
    rw [buffer_entry e]
    exact address_aligned e _ (by decide)
  · intro i hi
    apply address_outside e d s
    have arg := offset_in e.geometry.inputValid
      (show inside p.input p.request 16 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi
    exact fun used => e.geometry.protect_input arg (child_mutable used)
  · intro r hr i hi
    apply address_outside e d s
    obtain ⟨valid,st,_,stack,_⟩ := z.text.mapping r hr
    have code := offset_in valid (show inside (Region.mk r.1 r.2.length) r.1 r.2.length
      from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi
    rintro (ram|⟨hit,_⟩)
    · exact st _ code ram
    · exact stack _ code (stack_in hit)
  · change _get_Mstatus_MPRV g.status = _
    rw [statusEq];exact mp
  · intro m f
    obtain ⟨_,mode,_,_,ok⟩ := e.translation m (lift f)
    exact ⟨mode,ok⟩

theorem RecordsStart.platform (h : RecordsStart a s) (e : Loaded l a) (z : RecordEnv a d)
    (live : repeated a = false) : Platform (recordGuest a d s) :=
  ⟨h.grants e z live,fun m f => z.platform.leafRAM m (child_frame e h.fixed f),
    fun m f => z.platform.leafWord m (child_frame e h.fixed f),fun m f => z.platform.record m (child_frame e h.fixed f),
    fun m f => z.platform.space m (child_frame e h.fixed f),
    fun m t fm ft => z.platform.ring m t (child_frame e h.fixed fm) (child_frame e h.fixed ft)⟩

def RecordsStart.call (h : RecordsStart a s) (e : Loaded l a) (z : RecordEnv a d)
    (live : repeated a = false) : {g : Guest // Platform g} :=
  ⟨recordGuest a d s,h.platform e z live⟩

theorem RecordsStart.total (h : RecordsStart a s) (e : Loaded l a) (z : RecordEnv a d)
    (live : repeated a = false) :
    ∃ es t, RecordRun a d s es t ∧
      DropSpaceRecords.Registered.Witness model (h.call e z live) t es := by
  obtain ⟨t,es,w⟩ := DropSpaceRecords.RISCV64.linux_equal.terminationAndBounds.1 (h.call e z live)
  exact ⟨es,t,⟨w.first,w.execution⟩,w⟩

end Quic.DiscardSpace.Machine.RISCV64
