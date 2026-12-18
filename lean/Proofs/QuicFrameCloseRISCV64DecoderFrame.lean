import Proofs.QuicFrameCloseRISCV64DecoderGrant
import Expected.QuicFrameCloseRISCV64Children
import Proofs.QuicFrameCloseDecoderResult
import Proofs.QuicV3RISCV64Equal
noncomputable section
namespace Quic.FrameClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}



open Quic.Lookup (atByte)

theorem spillAfterDecode (e : Loaded load a) (h : DecoderReady a s)
    (diff : Change a.b .linuxRV (bytes a s) (bytes a t)) :
    Spill (saveBase a.b) (saved a) (bytes a t) := by
  intro j hj
  rw [diff.saved e.geometry (save_cell e j hj)]
  · exact h.held.spill _ hj
  rw [save_address e _ hj,e.geometry.output.2.1]
  change j < 13 at hj
  left
  have off : outputAt .linuxRV = 112 := by rfl
  unfold saveBase
  rw [frame_eq _]
  unfold buffers
  omega

open Quic.RISCV64.WordRAM

theorem rvOutputByte (g : Geometry .linuxRV a.b) {v : Address}
    (hit : (a.b.args .linuxRV).result.Contains v) : canWrite a.b v 1 := by
  have hi := submem (outputInside g) hit
  exact ⟨.inl rfl,Nat.mod_one _,.inr ⟨hi.1,hi.2⟩⟩

theorem rvResult (e : Loaded load a) (d : DecoderLease a) (h : DecoderReady a s)
    (outside : V3.RVBody.Frame (decoderInvocation e d h) t) :
    Change a.b .linuxRV (bytes a s) (bytes a t) := by
  intro v no
  have eq : t.mem[(a.physical v).toNat]? = s.mem[(a.physical v).toNat]? := by
    apply outside
    intro u hu he
    have same := e.writeInjective u v 1 (rvOutputByte (a := a) e.geometry hu)
      0 (by decide)
    have uv : u = v := by
      simpa using same (by simpa using BitVec.eq_of_toNat_eq he.symm)
    exact no (uv ▸ hu)
  simp [bytes,mappedBytesView,v.isLt,mappedRead,eq]

theorem scratchOK {r : Register} (hr : V3.RVBody.scratch r) : duringCall r := by
  simp only [V3.RVBody.scratch,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [duringCall,volatileReg,ScratchRegister]

theorem decoderFrame (e : Loaded load a) (d : DecoderLease a) (h : DecoderReady a s)
    (abi : Quic.V3.RVBody.ABI (decoderInvocation e d h) t)
    (outside : Quic.V3.RVBody.Frame (decoderInvocation e d h) t) :
    Control a (original a) t := by
  have g := e.geometry
  have c := h.held

  obtain ⟨pc,resident,keep⟩ := abi
  have diff := rvResult e d h outside
  have framed : Framed a t := by
    refine ⟨⟨fun r no => (c.frame.1.regs r no).trans (keep r (fun bad => no (scratchOK bad))).symm,
      ?_, c.frame.1.retains.trans resident⟩,?_⟩
    · intro i hi
      apply (c.frame.1.ram i hi).trans
      symm
      apply outside
      intro u hu eq
      have bad := e.writesApart u 1 (rvOutputByte (a := a) g hu) 0 (by decide)
      change i = (a.physical u).toNat at eq
      subst i
      exact bad (by simpa using hi)
    · intro v safe
      exact (diff v (fun h => safe.2 (submem (outputInside g) h))).trans (c.frame.2 v safe)
  refine ⟨framed,diff.view g c.view,spillAfterDecode e h diff,?_,?_,?_,?_⟩
  · exact (keep .x2 (by simp [V3.RVBody.scratch])).trans c.sp
  · exact (keep .x9 (by simp [V3.RVBody.scratch])).trans c.state
  · exact (keep .x18 (by simp [V3.RVBody.scratch])).trans c.now
  · exact (keep .x19 (by simp [V3.RVBody.scratch])).trans c.request

end Quic.FrameClose.RISCV64
