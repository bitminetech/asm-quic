import Proofs.QuicFrameAckRISCV64DecoderRun
import Proofs.QuicFrameAckRISCV64CallSites
import Proofs.QuicFrameAckChange

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView)
open Quic.Baseline (Region Equal)
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.TPRead.Registered (readsImage)
open Quic.Lookup (atByte)

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000


open Quic.Slot.Registered (Obs)

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine} {j : TripleSite} {i : Nat}

theorem decoderByte (g : Geometry .linuxRV a.b) {v : Address}
    (hit : (j.args .linuxRV a.b i).result.Contains v) : canWrite a.b v 1 := by
  refine ⟨.inl rfl,Nat.mod_one _,?_⟩
  rcases (j.resultAccess g hit).1 with hv|hv|hv|hv
  · exact .inl ⟨hv.1,hv.2⟩
  · exact .inr (.inl ⟨hv.1,hv.2⟩)
  · exact .inr (.inr (.inl ⟨hv.1,hv.2⟩))
  · exact .inr (.inr (.inr ⟨hv.1,hv.2⟩))

theorem scratchOK {r : Register} (hr : V3.RVBody.scratch r) : duringCall r := by
  simp only [V3.RVBody.scratch,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [duringCall,volatileReg,ScratchRegister]

theorem decoderFrame (e : Loaded l a) (d : DecoderLease a) (h : DecoderReady a s j i)
    (abi : V3.RVBody.ABI (decoderInvocation e d h) t) (present : RetainsRegs s t)
    (outside : V3.RVBody.Frame (decoderInvocation e d h) t) :
    CallFrame a t ∧ UnchangedExcept (j.args .linuxRV a.b i).result
      (bytes a s) (bytes a t) := by
  have g := e.geometry
  obtain ⟨_,resident,keep⟩ := abi
  constructor
  · refine ⟨fun r no => (h.frame.regs r no).trans (keep r (fun bad => no (scratchOK bad))).symm,
      ?_,h.frame.retains.trans resident,fun r mem hr => present r (h.frame.present r mem hr)⟩
    intro n fixed
    apply (h.frame.ram n fixed).trans
    symm
    apply outside
    intro u hu eq
    have bad := e.writesApart u 1 (decoderByte (a := a) (j := j) (i := i) g hu) 0 (by decide)
    change n = (a.physical u).toNat at eq
    subst n
    exact bad (by simpa using fixed)
  · intro v no
    have eq : t.mem[(a.physical v).toNat]? = s.mem[(a.physical v).toNat]? := by
      apply outside
      intro u hu he
      have same := e.writeInjective u v 1 (decoderByte (a := a) (j := j) (i := i) g hu)
        0 (by decide)
      have uv : u = v := by
        simpa using same (by simpa using BitVec.eq_of_toNat_eq he.symm)
      exact no (uv ▸ hu)
    simp [bytes,mappedBytesView,v.isLt,mappedRead,eq]

end Quic.FrameAck.RISCV64
